require import AllCore Int List Distr StdOrder UCBasicTypes AddressedPort AddressedGExec ContextGExec.
require import MultiRound MultiRoundSimulation SharedClock.

(* The environment's source ports are runtime identities. Candidate payloads
   carry the destination scope and value; their owner comes from the table. *)
type 'm paper_env_call = [
  PortRequest of port & address_env | PortBind of port & port & application_port |
  PortSubmit of port & int & int & int | PaperToAdv of 'm |
  PaperToAux of int & 'm | PaperOutput of bool
].
type ('m,'z) paper_env = 'z -> 'm signal -> 'z * 'm paper_env_call.
type 'z paper_env_state = 'z * bindings.

op paper_public_request (req : address_env) =
  with req = OpenPolicy _ _ _ _ => true
  with req = AdvanceReference => true
  with req = GetReference => true
  with req = _ => false.

op compile_call ['m] (authority : port) (table : bindings) (cmd : 'm paper_env_call)
    : bindings * 'm env_action =
  with cmd = PortRequest sender req =>
    (table,if paper_public_request req /\ direct_request_allowed authority sender req
           then EnvWire req else EnvLocal (WireReply Denied))
  with cmd = PortBind sender target scope =>
    let registered = add_binding table authority sender target scope in
    if registered = None then (table,EnvLocal (WireReply Denied))
    else (oget registered,EnvLocal (OwnerBound scope))
  with cmd = PortSubmit sender sid h v =>
    let request = submit_for table sender sid h v in
    (table,if request = None then EnvLocal (WireReply Denied) else EnvWire (oget request))
  with cmd = PaperToAdv m => (table,EnvToAdv m)
  with cmd = PaperToAux sid m => (table,EnvToAux sid m)
  with cmd = PaperOutput b => (table,Halt b).

op compile_environment ['m 'z] (authority : port) (program : ('m,'z) paper_env)
    (s : 'z paper_env_state) (input : 'm signal) : 'z paper_env_state * 'm env_action =
  let response = program s.`1 input in
  let next = compile_call authority s.`2 response.`2 in
  ((response.`1,next.`1),next.`2).

op add_empty_bindings ['z 'a 'x] (private_states : 'z * 'a * (int -> 'x))
    : 'z paper_env_state * 'a * (int -> 'x) =
  ((private_states.`1,[]),private_states.`2,private_states.`3).

lemma binding_is_local ['m] authority table sender target scope :
  env_wire_action (compile_call<:'m> authority table (PortBind sender target scope)).`2 = None.
proof. rewrite /=; by case (add_binding table authority sender target scope = None). qed.

lemma raw_submission_has_no_wire ['m] authority table sender caller sid h v :
  env_wire_action (compile_call<:'m> authority table
    (PortRequest sender (SubmitFrom caller sid h v))).`2 = None.
proof. done. qed.

lemma compiled_input_has_bound_owner ['m] authority table sender sid h v caller :
  env_wire_action (compile_call<:'m> authority table (PortSubmit sender sid h v)).`2 =
    Some (Environment (SubmitFrom caller sid h v)) =>
  (sender,caller) \in table /\ caller.`1 = sid /\ caller.`2 = h.
proof.
rewrite /= /submit_for.
case _: (port_binding table sender sid h) => [|bound] binding //=.
move=> <-.
exact (binding_provenance table sender sid h bound binding).
qed.

(* A boundary is where a context machine can be activated. No context
   machine runs while a request or reply is in flight. A local action
   occupies the same three-slot block using two silent padding steps. *)
type ('w,'z,'a,'x,'m) routed_state = [
  Boundary of ('w,'z,'a,'x,'m) context_state |
  RequestInFlight of ('w,'z,'a,'x,'m) context_state & actor & address_input |
  ReplyInFlight of ('w,'z,'a,'x,'m) context_state & actor & address_notice |
  LocalDone of ('w,'z,'a,'x,'m) context_state |
  LocalPad of ('w,'z,'a,'x,'m) context_state
].

op prepare_env ['w 'z 'a 'x 'm] wire
    (s : ('w,'z,'a,'x,'m) context_state) (act : 'm env_action) =
  with act = EnvWire req => RequestInFlight s EnvActor (Environment req)
  with act = _ => LocalDone (run_env wire s act).
op prepare_adv ['w 'z 'a 'x 'm] wire
    (s : ('w,'z,'a,'x,'m) context_state) (act : 'm adv_action) =
  with act = AdvWire req => RequestInFlight s AdvActor (Schedule req)
  with act = _ => LocalDone (run_adv wire s act).
op prepare_aux ['w 'z 'a 'x 'm] wire
    (s : ('w,'z,'a,'x,'m) context_state) sid (act : 'm aux_action) =
  with act = AuxReadClock => RequestInFlight s (AuxActor sid) (Schedule ReadReference)
  with act = _ => LocalDone (run_aux wire s sid act).

op prepare_actor ['w 'z 'a 'x 'm] wire
    (z : ('m,'z) env_reaction) (a : ('m,'a) adv_reaction) (x : ('m,'x) aux_reaction)
    (s : ('w,'z,'a,'x,'m) context_state) (owner : actor) =
  with owner = EnvActor =>
    let next = z s.`2.`1 s.`3.`2 in
    prepare_env wire (s.`1,(next.`1,s.`2.`2,s.`2.`3),s.`3,s.`4) next.`2
  with owner = AdvActor =>
    let next = a s.`2.`2 s.`3.`2 in
    prepare_adv wire (s.`1,(s.`2.`1,next.`1,s.`2.`3),s.`3,s.`4) next.`2
  with owner = AuxActor sid =>
    let next = x sid (s.`2.`3 sid) s.`3.`2 in
    prepare_aux wire (s.`1,(s.`2.`1,s.`2.`2,put_aux s.`2.`3 sid next.`1),s.`3,s.`4) sid next.`2.

op routed_recipient (from : actor) (out : address_notice) =
  with from = EnvActor => env_reply_actor out
  with from = AdvActor => if addressed_decision out then EnvActor else AdvActor
  with from = AuxActor sid => AuxActor sid.

op micro_step ['w 'z 'a 'x 'm]
    (wire : 'w addressed_state -> address_input -> 'w addressed_state * address_notice)
    (z : ('m,'z) env_reaction) (a : ('m,'a) adv_reaction) (x : ('m,'x) aux_reaction)
    (state : ('w,'z,'a,'x,'m) routed_state) =
  with state = Boundary s =>
    if s.`4 <> None then LocalDone s else prepare_actor wire z a x s s.`3.`1
  with state = RequestInFlight s source req =>
    let result = wire s.`1 req in
    ReplyInFlight (result.`1,s.`2,s.`3,s.`4) source result.`2
  with state = ReplyInFlight s source out =>
    Boundary (s.`1,s.`2,(routed_recipient source out,WireReply out),None)
  with state = LocalDone s => LocalPad s
  with state = LocalPad s => Boundary s.

op routed_round ['w 'z 'a 'x 'm] wire (z : ('m,'z) env_reaction) a x
    (state : ('w,'z,'a,'x,'m) routed_state) =
  let next = micro_step wire z a x in next (next (next state)).

lemma routed_round_refines_context ['w 'z 'a 'x 'm] wire
    (z : ('m,'z) env_reaction) a x (s : ('w,'z,'a,'x,'m) context_state) :
  routed_round wire z a x (Boundary s) = Boundary (context_step wire z a x s).
proof.
rewrite /routed_round /context_step /=.
case (s.`4 = None) => active; last by rewrite /= active.
rewrite /= active /=.
case: (s.`3.`1) => [| |sid] /=.
- rewrite /for_env /=; by case: ((z s.`2.`1 s.`3.`2).`2).
- rewrite /for_adv /=; by case: ((a s.`2.`2 s.`3.`2).`2).
rewrite /for_aux /=; by case: ((x sid (s.`2.`3 sid) s.`3.`2).`2).
qed.

op boundary_observation ['w 'z 'a 'x 'm] (state : ('w,'z,'a,'x,'m) routed_state) =
  with state = Boundary s => if s.`4 = None then Some s.`3 else None
  with state = _ => None.

op routed_output ['w 'z 'a 'x 'm] (state : ('w,'z,'a,'x,'m) routed_state) =
  with state = Boundary s => s.`4
  with state = _ => None.

lemma in_flight_is_internal ['w 'z 'a 'x 'm] (s : ('w,'z,'a,'x,'m) context_state) source q out :
  boundary_observation (RequestInFlight s source q) = None /\
  boundary_observation (ReplyInFlight s source out) = None.
proof. done. qed.

lemma routed_prefix_refines_context ['w 'z 'a 'x 'm] wire
    (z : ('m,'z) env_reaction) a x (s : ('w,'z,'a,'x,'m) context_state) n :
  0 <= n =>
  iter n (routed_round wire z a x) (Boundary s) =
  Boundary (iter n (context_step wire z a x) s).
proof.
elim/intind: n => [|n hn ih].
- by rewrite !iter0.
by rewrite !iterS // ih routed_round_refines_context.
qed.

(* A single counter measures primitive dispatch steps as well as blocks. *)
lemma micro_budget_counts ['w 'z 'a 'x 'm] wire
    (z : ('m,'z) env_reaction) a x (st : ('w,'z,'a,'x,'m) routed_state) budget :
  0 <= budget =>
  iter (3 * budget) (micro_step wire z a x) st = iter budget (routed_round wire z a x) st.
proof.
elim/intind: budget => [|n hn ih].
- by rewrite /= !iter0.
have three : 3 * (n + 1) = ((3 * n + 1) + 1) + 1.
- by rewrite mulzDr mulz1 -!addzA.
have pos : 0 <= 3 * n by apply IntOrder.mulr_ge0.
have pos1 : 0 <= 3 * n + 1 by apply addz_ge0.
have pos2 : 0 <= (3 * n + 1) + 1 by apply addz_ge0.
by rewrite three (iterS _ _ _ pos2) (iterS _ _ _ pos1) (iterS _ _ _ pos) (iterS _ _ _ hn) ih /routed_round.
qed.

op routed_view ['w 'z 'a 'x 'm] wire (z : ('m,'z) env_reaction) a x
    (state : ('w,'z,'a,'x,'m) routed_state) (budget : unit list) : (actor * 'm signal) list =
  with budget = [] => []
  with budget = _ :: rest =>
    let unseen = routed_view wire z a x (routed_round wire z a x state) rest in
    let obs = boundary_observation state in
    if obs = None then unseen else oget obs :: unseen.

lemma real_ideal_routed_view ['z 'a 'x 'm] (z : ('m,'z) env_reaction) a x
    (s : (mr_history,'z,'a relay_state,'x,'m) context_state) budget :
  context_legal s =>
  routed_view addressed_real z a x (Boundary (lift_context s)) budget =
  routed_view addressed_ideal z (simulate_adv a) x (Boundary s) budget.
proof.
elim: budget s => [|_ tail ih] //= s legal.
rewrite !routed_round_refines_context.
case: (context_step_pair s z a x legal) => paired good.
by rewrite paired (ih _ good) /lift_context /=.
qed.

op routed_real_gexec ['t 'm 'z 'a 'x] (authority : port) (coins : 't distr)
    (init : 't -> 'z * 'a * (int -> 'x)) (z : ('m,'z) paper_env) a x budget =
  dmap coins (fun tape =>
    routed_output (iter (3 * budget) (micro_step addressed_real (compile_environment authority z) a x)
       (Boundary (context_initial (add_empty_bindings (init tape)))))).

op routed_ideal_gexec ['t 'm 'z 'a 'x] (authority : port) (coins : 't distr)
    (init : 't -> 'z * 'a * (int -> 'x)) (z : ('m,'z) paper_env) a x budget =
  dmap coins (fun tape =>
    routed_output (iter (3 * budget) (micro_step addressed_ideal (compile_environment authority z) (simulate_adv a) x)
       (Boundary (context_initial (relay_initial (add_empty_bindings (init tape))))))).

lemma routed_real_projects ['t 'm 'z 'a 'x] authority (coins : 't distr) init
    (z : ('m,'z) paper_env) (a : ('m,'a) adv_reaction) (x : ('m,'x) aux_reaction) budget :
  0 <= budget =>
  routed_real_gexec authority coins init z a x budget =
  real_context_gexec coins (fun t => add_empty_bindings (init t)) (compile_environment authority z) a x budget.
proof.
move=> nonnegative; rewrite /routed_real_gexec /real_context_gexec /real_context_run.
apply eq_dmap=> tape.
by rewrite micro_budget_counts // routed_prefix_refines_context.
qed.

lemma routed_ideal_projects ['t 'm 'z 'a 'x] authority (coins : 't distr) init
    (z : ('m,'z) paper_env) (a : ('m,'a) adv_reaction) (x : ('m,'x) aux_reaction) budget :
  0 <= budget =>
  routed_ideal_gexec authority coins init z a x budget =
  ideal_context_gexec coins (fun t => add_empty_bindings (init t)) (compile_environment authority z) a x budget.
proof.
move=> nonnegative; rewrite /routed_ideal_gexec /ideal_context_gexec /ideal_context_run.
apply eq_dmap=> tape.
by rewrite micro_budget_counts // routed_prefix_refines_context.
qed.

lemma routed_gexec_distribution ['t 'm 'z 'a 'x] authority (coins : 't distr) init
    (z : ('m,'z) paper_env) (a : ('m,'a) adv_reaction) (x : ('m,'x) aux_reaction) budget :
  0 <= budget =>
  routed_real_gexec authority coins init z a x budget =
  routed_ideal_gexec authority coins init z a x budget.
proof.
move=> nonnegative; rewrite routed_real_projects // routed_ideal_projects //.
exact (context_gexec_distribution _ _ _ _ _ budget nonnegative).
qed.

lemma first_two_steps_are_internal ['w 'z 'a 'x 'm] wire
    (z : ('m,'z) env_reaction) a x (s : ('w,'z,'a,'x,'m) context_state) :
  let first = micro_step wire z a x (Boundary s) in
  boundary_observation first = None /\
  boundary_observation (micro_step wire z a x first) = None.
proof.
rewrite /=; case (s.`4 <> None) => done_output //=.
case: (s.`3.`1) => [| |sid] /=.
- by case: ((z s.`2.`1 s.`3.`2).`2).
- by case: ((a s.`2.`2 s.`3.`2).`2).
by case: ((x sid (s.`2.`3 sid) s.`3.`2).`2).
qed.

lemma decision_reply_bypasses_relay out :
  addressed_decision out => routed_recipient AdvActor out = EnvActor.
proof. by move=> decided; rewrite /= decided. qed.

lemma auxiliary_clock_reply_is_local sid now :
  routed_recipient (AuxActor sid) (Wrapped (TimeRead now)) = AuxActor sid.
proof. done. qed.
