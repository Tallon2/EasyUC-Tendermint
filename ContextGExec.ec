require import AllCore Int List Distr AddressedGExec SharedClock MultiRound MultiRoundSimulation.

(* Explicit activation and typed ports for the external context. A machine
   reads only its own private state and the signal delivered to it. *)
type actor = [ EnvActor | AdvActor | AuxActor of int ].
type 'm signal = [
  Boot | FromEnv of 'm | FromAdv of 'm | FromAux of int & 'm |
  WireReply of address_notice | AdvYield | OwnerBound of application_port
].
type 'm env_action = [ EnvWire of address_env | EnvToAdv of 'm | EnvToAux of int & 'm | Halt of bool | EnvLocal of 'm signal ].
type 'm adv_action = [ AdvWire of address_schedule | AdvToEnv of 'm | AdvToAux of int & 'm | Yield ].
type 'm aux_action = [
  AuxReadClock | AuxToEnv of 'm | AuxToAdv of 'm | AuxToAux of int & 'm
].

type ('m,'z) env_reaction = 'z -> 'm signal -> 'z * 'm env_action.
type ('m,'a) adv_reaction = 'a -> 'm signal -> 'a * 'm adv_action.
type ('m,'x) aux_reaction = int -> 'x -> 'm signal -> 'x * 'm aux_action.
type ('w,'z,'a,'x,'m) context_state =
  'w addressed_state * ('z * 'a * (int -> 'x)) * (actor * 'm signal) * bool option.

op context_initial ['w 'z 'a 'x 'm] (private_states : 'z * 'a * (int -> 'x))
    : ('w,'z,'a,'x,'m) context_state =
  (addressed_empty,private_states,(EnvActor,Boot),None).
op put_aux ['x] (states : int -> 'x) sid state =
  fun i => if i = sid then state else states i.

op is_candidate_receipt (out : shared_notice) =
  with out = CandidateReceipt _ _ _ _ => true
  with out = _ => false.
op env_reply_actor (out : address_notice) =
  with out = Wrapped notice => if is_candidate_receipt notice then AdvActor else EnvActor
  with out = _ => EnvActor.

op run_env ['w 'z 'a 'x 'm]
    (wire : 'w addressed_state -> address_input -> 'w addressed_state * address_notice)
    (state : ('w,'z,'a,'x,'m) context_state) (cmd : 'm env_action) : ('w,'z,'a,'x,'m) context_state =
  with cmd = EnvWire req =>
    let result = wire state.`1 (Environment req) in
    (result.`1,state.`2,(env_reply_actor result.`2,WireReply result.`2),None)
  with cmd = EnvToAdv m => (state.`1,state.`2,(AdvActor,FromEnv m),None)
  with cmd = EnvToAux sid m => (state.`1,state.`2,(AuxActor sid,FromEnv m),None)
  with cmd = Halt b => (state.`1,state.`2,state.`3,Some b)
  with cmd = EnvLocal msg => (state.`1,state.`2,(EnvActor,msg),None).

op run_adv ['w 'z 'a 'x 'm]
    (wire : 'w addressed_state -> address_input -> 'w addressed_state * address_notice)
    (state : ('w,'z,'a,'x,'m) context_state) (cmd : 'm adv_action) : ('w,'z,'a,'x,'m) context_state =
  with cmd = AdvWire req =>
    let result = wire state.`1 (Schedule req) in
    let target = if addressed_decision result.`2 then EnvActor else AdvActor in
    (result.`1,state.`2,(target,WireReply result.`2),None)
  with cmd = AdvToEnv m => (state.`1,state.`2,(EnvActor,FromAdv m),None)
  with cmd = AdvToAux sid m => (state.`1,state.`2,(AuxActor sid,FromAdv m),None)
  with cmd = Yield => (state.`1,state.`2,(EnvActor,AdvYield),None).

(* An external machine can call the public read-only clock port. Its
   return is routed back here, rather than creating an adversary callback. *)
op run_aux ['w 'z 'a 'x 'm]
    (wire : 'w addressed_state -> address_input -> 'w addressed_state * address_notice)
    (state : ('w,'z,'a,'x,'m) context_state) sid (cmd : 'm aux_action) : ('w,'z,'a,'x,'m) context_state =
  with cmd = AuxReadClock =>
    let result = wire state.`1 (Schedule ReadReference) in
    (result.`1,state.`2,(AuxActor sid,WireReply result.`2),None)
  with cmd = AuxToEnv m => (state.`1,state.`2,(EnvActor,FromAux sid m),None)
  with cmd = AuxToAdv m => (state.`1,state.`2,(AdvActor,FromAux sid m),None)
  with cmd = AuxToAux target m => (state.`1,state.`2,(AuxActor target,FromAux sid m),None).

op for_env ['w 'z 'a 'x 'm]
    (wire : 'w addressed_state -> address_input -> 'w addressed_state * address_notice)
    (react : ('m,'z) env_reaction) (s : ('w,'z,'a,'x,'m) context_state) =
  let n = react s.`2.`1 s.`3.`2 in
  run_env wire (s.`1,(n.`1,s.`2.`2,s.`2.`3),s.`3,s.`4) n.`2.
op for_adv ['w 'z 'a 'x 'm]
    (wire : 'w addressed_state -> address_input -> 'w addressed_state * address_notice)
    (react : ('m,'a) adv_reaction) (s : ('w,'z,'a,'x,'m) context_state) =
  let n = react s.`2.`2 s.`3.`2 in
  run_adv wire (s.`1,(s.`2.`1,n.`1,s.`2.`3),s.`3,s.`4) n.`2.
op for_aux ['w 'z 'a 'x 'm]
    (wire : 'w addressed_state -> address_input -> 'w addressed_state * address_notice)
    (react : ('m,'x) aux_reaction) (s : ('w,'z,'a,'x,'m) context_state) sid =
  let n = react sid (s.`2.`3 sid) s.`3.`2 in
  run_aux wire (s.`1,(s.`2.`1,s.`2.`2,put_aux s.`2.`3 sid n.`1),s.`3,s.`4) sid n.`2.

op select_actor ['w 'z 'a 'x 'm]
    (wire : 'w addressed_state -> address_input -> 'w addressed_state * address_notice)
    (z : ('m,'z) env_reaction) (a : ('m,'a) adv_reaction) (x : ('m,'x) aux_reaction)
    (s : ('w,'z,'a,'x,'m) context_state) (turn : actor) =
  with turn = EnvActor => for_env wire z s
  with turn = AdvActor => for_adv wire a s
  with turn = AuxActor sid => for_aux wire x s sid.
op context_step ['w 'z 'a 'x 'm]
    (wire : 'w addressed_state -> address_input -> 'w addressed_state * address_notice)
    (z : ('m,'z) env_reaction) (a : ('m,'a) adv_reaction) (x : ('m,'x) aux_reaction)
    (s : ('w,'z,'a,'x,'m) context_state) =
  if s.`4 <> None then s else select_actor wire z a x s s.`3.`1.

(* A single simulator construction for each A, independent of the
   environment, auxiliary programs, and their random tapes. *)
type 'a relay_state = [ WrappedAdv of 'a ].
op unpack_adv ['a] (s : 'a relay_state) : 'a =
  with s = WrappedAdv a => a.
op simulate_adv ['a 'm] (a : ('m,'a) adv_reaction) (s : 'a relay_state) (msg : 'm signal) =
  let next = a (unpack_adv s) msg in (WrappedAdv next.`1,next.`2).

op lift_context ['z 'a 'x 'm] (s : (mr_history,'z,'a relay_state,'x,'m) context_state)
    : (multi_real_state,'z,'a,'x,'m) context_state =
  (lift_addressed s.`1,(s.`2.`1,unpack_adv s.`2.`2,s.`2.`3),s.`3,s.`4).

op context_legal ['z 'a 'x 'm] (s : (mr_history,'z,'a relay_state,'x,'m) context_state) =
  legal_sessions s.`1.`1.

lemma context_initial_pair ['z 'a 'x 'm] (private_states : 'z * 'a * (int -> 'x)) :
  lift_context (context_initial<:mr_history,'z,'a relay_state,'x,'m>
                   (private_states.`1, WrappedAdv private_states.`2, private_states.`3)) =
  context_initial<:multi_real_state,'z,'a,'x,'m> private_states.
proof.
case: private_states => p q r.
by rewrite /context_initial /lift_context /= addressed_start_pair.
qed.

lemma context_initial_legal ['z 'a 'x 'm] (states : 'z * 'a relay_state * (int -> 'x)) :
  context_legal (context_initial<:mr_history,'z,'a relay_state,'x,'m> states).
proof. exact initial_legal. qed.

lemma env_action_pair ['z 'a 'x 'm] (s : (mr_history,'z,'a relay_state,'x,'m) context_state) cmd :
  context_legal s =>
  let out = run_env addressed_ideal s cmd in
  run_env addressed_real (lift_context s) cmd = lift_context out /\ context_legal out.
proof.
move=> legal; case: cmd => [req|m|sid m|b|msg] /=.
- case: (addressed_step_pair s.`1 (Environment req) legal) => eq inv.
  by rewrite /lift_context /context_legal /= eq /= inv.
by move: legal; rewrite /lift_context /context_legal /=.
by move: legal; rewrite /lift_context /context_legal /=.
by move: legal; rewrite /lift_context /context_legal /=.
by move: legal; rewrite /lift_context /context_legal /=.
qed.

lemma adv_action_pair ['z 'a 'x 'm] (s : (mr_history,'z,'a relay_state,'x,'m) context_state) cmd :
  context_legal s =>
  let out = run_adv addressed_ideal s cmd in
  run_adv addressed_real (lift_context s) cmd = lift_context out /\ context_legal out.
proof.
move=> legal; case: cmd => [req|m|sid m|] /=.
- case: (addressed_step_pair s.`1 (Schedule req) legal) => eq inv.
  by rewrite /lift_context /context_legal /= eq /= inv.
by move: legal; rewrite /lift_context /context_legal /=.
by move: legal; rewrite /lift_context /context_legal /=.
by move: legal; rewrite /lift_context /context_legal /=.
qed.

lemma aux_action_pair ['z 'a 'x 'm] (s : (mr_history,'z,'a relay_state,'x,'m) context_state) sid cmd :
  context_legal s =>
  let out = run_aux addressed_ideal s sid cmd in
  run_aux addressed_real (lift_context s) sid cmd = lift_context out /\ context_legal out.
proof.
move=> legal; case: cmd => [|m|m|target m] /=.
- case: (addressed_step_pair s.`1 (Schedule ReadReference) legal) => eq inv.
  by rewrite /lift_context /context_legal /= eq /= inv.
by move: legal; rewrite /lift_context /context_legal /=.
by move: legal; rewrite /lift_context /context_legal /=.
by move: legal; rewrite /lift_context /context_legal /=.
qed.

lemma for_env_pair ['z 'a 'x 'm] (s : (mr_history,'z,'a relay_state,'x,'m) context_state) z :
  context_legal s =>
  let out = for_env addressed_ideal z s in
  for_env addressed_real z (lift_context s) = lift_context out /\ context_legal out.
proof.
move=> legal; rewrite /for_env /lift_context /=.
pose n := z s.`2.`1 s.`3.`2.
pose updated := (s.`1,(n.`1,s.`2.`2,s.`2.`3),s.`3,s.`4).
exact (env_action_pair updated n.`2 legal).
qed.

lemma for_adv_pair ['z 'a 'x 'm] (s : (mr_history,'z,'a relay_state,'x,'m) context_state) a :
  context_legal s =>
  let out = for_adv addressed_ideal (simulate_adv a) s in
  for_adv addressed_real a (lift_context s) = lift_context out /\ context_legal out.
proof.
move=> legal; rewrite /for_adv /simulate_adv /lift_context /=.
pose n := a (unpack_adv s.`2.`2) s.`3.`2.
pose updated := (s.`1,(s.`2.`1,WrappedAdv n.`1,s.`2.`3),s.`3,s.`4).
exact (adv_action_pair updated n.`2 legal).
qed.

lemma for_aux_pair ['z 'a 'x 'm] (s : (mr_history,'z,'a relay_state,'x,'m) context_state) x sid :
  context_legal s =>
  let out = for_aux addressed_ideal x s sid in
  for_aux addressed_real x (lift_context s) sid = lift_context out /\ context_legal out.
proof.
move=> legal; rewrite /for_aux /lift_context /=.
pose n := x sid (s.`2.`3 sid) s.`3.`2.
pose updated := (s.`1,(s.`2.`1,s.`2.`2,put_aux s.`2.`3 sid n.`1),s.`3,s.`4).
exact (aux_action_pair updated sid n.`2 legal).
qed.

lemma context_step_pair ['z 'a 'x 'm] (s : (mr_history,'z,'a relay_state,'x,'m) context_state) z a x :
  context_legal s =>
  let out = context_step addressed_ideal z (simulate_adv a) x s in
  context_step addressed_real z a x (lift_context s) = lift_context out /\ context_legal out.
proof.
move=> legal; rewrite /context_step.
have terminal : (lift_context s).`4 = s.`4 by done.
have turn : (lift_context s).`3.`1 = s.`3.`1 by done.
rewrite terminal turn.
case (s.`4 = None) => halted /=; last by rewrite legal.
case: (s.`3.`1) => [ | | sid] /=.
- exact (for_env_pair s z legal).
- exact (for_adv_pair s a legal).
exact (for_aux_pair s x sid legal).
qed.

lemma context_iteration_pair ['z 'a 'x 'm]
    (s : (mr_history,'z,'a relay_state,'x,'m) context_state) z a x budget :
  0 <= budget => context_legal s =>
  let out = iter budget (context_step addressed_ideal z (simulate_adv a) x) s in
  iter budget (context_step addressed_real z a x) (lift_context s) = lift_context out /\
  context_legal out.
proof.
move=> bound legal.
elim/intind: budget bound => [|n hn ih].
- by rewrite !iter0 // legal.
rewrite !iterS //.
case: ih => /= paired inv.
rewrite paired.
exact (context_step_pair _ z a x inv).
qed.

op relay_initial ['z 'a 'x] (initial : 'z * 'a * (int -> 'x)) =
  (initial.`1,WrappedAdv initial.`2,initial.`3).

op real_context_run ['m 'z 'a 'x] (z : ('m,'z) env_reaction) (a : ('m,'a) adv_reaction)
    (x : ('m,'x) aux_reaction) initial budget =
  iter budget (context_step addressed_real z a x) (context_initial initial).
op ideal_context_run ['m 'z 'a 'x] (z : ('m,'z) env_reaction) (a : ('m,'a) adv_reaction)
    (x : ('m,'x) aux_reaction) initial budget =
  iter budget (context_step addressed_ideal z (simulate_adv a) x)
    (context_initial (relay_initial initial)).

lemma context_run_pair ['m 'z 'a 'x] (z : ('m,'z) env_reaction) (a : ('m,'a) adv_reaction)
    (x : ('m,'x) aux_reaction) initial budget :
  0 <= budget => real_context_run z a x initial budget = lift_context (ideal_context_run z a x initial budget).
proof.
move=> bound; rewrite /real_context_run /ideal_context_run.
have initial_pair :
  lift_context (context_initial<:mr_history,'z,'a relay_state,'x,'m> (relay_initial initial)) =
  context_initial<:multi_real_state,'z,'a,'x,'m> initial by apply context_initial_pair.
rewrite -initial_pair.
case: (context_iteration_pair (context_initial (relay_initial initial)) z a x budget bound
  (context_initial_legal (relay_initial initial))) => /= paired _.
exact paired.
qed.

(* The joint tape may include independently sampled coins, shared public
   input, or any specified correlation. Each machine gets only its own
   initialized private state and later signals. None means no Halt yet. *)
op real_context_gexec ['t 'm 'z 'a 'x] (coins : 't distr) (initialize : 't -> 'z * 'a * (int -> 'x))
    (z : ('m,'z) env_reaction) (a : ('m,'a) adv_reaction) (x : ('m,'x) aux_reaction) budget
    : bool option distr =
  dmap coins (fun tape => (real_context_run z a x (initialize tape) budget).`4).
op ideal_context_gexec ['t 'm 'z 'a 'x] (coins : 't distr) (initialize : 't -> 'z * 'a * (int -> 'x))
    (z : ('m,'z) env_reaction) (a : ('m,'a) adv_reaction) (x : ('m,'x) aux_reaction) budget
    : bool option distr =
  dmap coins (fun tape => (ideal_context_run z a x (initialize tape) budget).`4).

lemma context_gexec_distribution ['t 'm 'z 'a 'x] (coins : 't distr)
    (initialize : 't -> 'z * 'a * (int -> 'x)) (z : ('m,'z) env_reaction)
    (a : ('m,'a) adv_reaction) (x : ('m,'x) aux_reaction) budget :
  0 <= budget =>
  real_context_gexec coins initialize z a x budget = ideal_context_gexec coins initialize z a x budget.
proof.
move=> bound; rewrite /real_context_gexec /ideal_context_gexec.
apply eq_dmap=> tape; by rewrite (context_run_pair z a x (initialize tape) budget bound).
qed.

lemma context_gexec_true_probability ['t 'm 'z 'a 'x] (coins : 't distr)
    (initialize : 't -> 'z * 'a * (int -> 'x)) (z : ('m,'z) env_reaction)
    (a : ('m,'a) adv_reaction) (x : ('m,'x) aux_reaction) budget :
  0 <= budget =>
  mu1 (real_context_gexec coins initialize z a x budget) (Some true) =
  mu1 (ideal_context_gexec coins initialize z a x budget) (Some true).
proof. by move=> bound; rewrite (context_gexec_distribution coins initialize z a x budget bound). qed.

lemma aux_state_kept ['x] (states : int -> 'x) sid other state :
  other <> sid => put_aux states sid state other = states other.
proof. by rewrite /put_aux; case (other = sid). qed.

lemma public_clock_view ['w] (initial : 'w) history add_input run (s : 'w addressed_state) :
  addressed_step (shared_step initial history add_input run) s (Schedule ReadReference) =
  (s,Wrapped (TimeRead s.`1.`1)).
proof. by case: s => g b; rewrite /addressed_step /=. qed.

lemma auxiliary_reads_without_mutating ['w 'z 'a 'x 'm] (initial : 'w) history add_input run
    (s : ('w,'z,'a,'x,'m) context_state) sid :
  run_aux (addressed_step (shared_step initial history add_input run)) s sid AuxReadClock =
  (s.`1,s.`2,(AuxActor sid,WireReply (Wrapped (TimeRead s.`1.`1.`1))),None).
proof. by rewrite /= public_clock_view. qed.

lemma adversary_schedule_typed books cmd req :
  schedule_request books cmd = Some req => exists act, req = SchedulerInput act.
proof.
case: cmd => [ | sid action | sid h p id | sid h holder target id] /=.
- by move=> <-; exists ReadShared.
- case (allowed_activation action) => active //=; by move=> <-; exists (InSession sid action).
- move=> derived.
  case: (resolved_request_has_packet books sid h p id req derived) => book m [_ [_ ->]].
  by exists (InSession sid (DeliverFrom sid p m)).
done.
qed.

lemma addressed_scheduler_keeps_time ['w] (initial : 'w) history add_input run (s : 'w addressed_state) cmd :
  (addressed_step (shared_step initial history add_input run) s (Schedule cmd)).`1.`1.`1 = s.`1.`1.
proof.
rewrite address_projection /=.
case _: (schedule_request s.`2 cmd) => [|req] derived //=.
case: (adversary_schedule_typed s.`2 cmd req derived) => act ->.
exact (scheduler_cannot_advance initial history add_input run s.`1 act).
qed.

lemma honest_decision_routed_to_environment ['w 'z 'a 'x 'm]
    (wire : 'w addressed_state -> address_input -> 'w addressed_state * address_notice)
    (s : ('w,'z,'a,'x,'m) context_state) req :
  addressed_decision (wire s.`1 (Schedule req)).`2 =>
  (run_adv wire s (AdvWire req)).`3 = (EnvActor,WireReply (wire s.`1 (Schedule req)).`2).
proof. by move=> hd; rewrite /= hd. qed.

(* Erase purely external interactions by extracting the at-most-one
   addressed request made by an activation. The exact command depends on
   the acting machine's current private state and incoming signal. *)
op env_wire_action ['m] (act : 'm env_action) : address_input option =
  with act = EnvWire request => Some (Environment request)
  with act = EnvToAdv _ => None
  with act = EnvToAux _ _ => None
  with act = Halt _ => None
  with act = EnvLocal _ => None.
op adv_wire_action ['m] (act : 'm adv_action) : address_input option =
  with act = AdvWire request => Some (Schedule request)
  with act = AdvToEnv _ => None
  with act = AdvToAux _ _ => None
  with act = Yield => None.
op aux_wire_action ['m] (act : 'm aux_action) : address_input option =
  with act = AuxReadClock => Some (Schedule ReadReference)
  with act = AuxToEnv _ => None
  with act = AuxToAdv _ => None
  with act = AuxToAux _ _ => None.

op request_by_actor ['w 'z 'a 'x 'm]
    (z : ('m,'z) env_reaction) (a : ('m,'a) adv_reaction) (x : ('m,'x) aux_reaction)
    (s : ('w,'z,'a,'x,'m) context_state) (turn : actor) : address_input option =
  with turn = EnvActor => env_wire_action (z s.`2.`1 s.`3.`2).`2
  with turn = AdvActor => adv_wire_action (a s.`2.`2 s.`3.`2).`2
  with turn = AuxActor sid => aux_wire_action (x sid (s.`2.`3 sid) s.`3.`2).`2.

op context_request ['w 'z 'a 'x 'm]
    (z : ('m,'z) env_reaction) (a : ('m,'a) adv_reaction) (x : ('m,'x) aux_reaction)
    (s : ('w,'z,'a,'x,'m) context_state) : address_input option =
  if s.`4 <> None then None else request_by_actor z a x s s.`3.`1.

op project_request ['w]
    (wire : 'w addressed_state -> address_input -> 'w addressed_state * address_notice)
    (s : 'w addressed_state) (req : address_input option) =
  if req = None then s else (wire s (oget req)).`1.

lemma context_wire_projection ['w 'z 'a 'x 'm]
    (wire : 'w addressed_state -> address_input -> 'w addressed_state * address_notice)
    (z : ('m,'z) env_reaction) (a : ('m,'a) adv_reaction) (x : ('m,'x) aux_reaction)
    (s : ('w,'z,'a,'x,'m) context_state) :
  (context_step wire z a x s).`1 = project_request wire s.`1 (context_request z a x s).
proof.
rewrite /context_step /context_request /project_request.
case (s.`4 = None) => active /=; last done.
case: (s.`3.`1) => [ | | sid] /=.
- rewrite /for_env /=; by case: ((z s.`2.`1 s.`3.`2).`2) => //=.
- rewrite /for_adv /=; by case: ((a s.`2.`2 s.`3.`2).`2) => //=.
rewrite /for_aux /=; by case: ((x sid (s.`2.`3 sid) s.`3.`2).`2).
qed.

op context_wire_trace ['w 'z 'a 'x 'm]
    (wire : 'w addressed_state -> address_input -> 'w addressed_state * address_notice)
    (z : ('m,'z) env_reaction) (a : ('m,'a) adv_reaction) (x : ('m,'x) aux_reaction)
    (s : ('w,'z,'a,'x,'m) context_state) (steps : unit list) : address_input list =
  with steps = [] => []
  with steps = _ :: tail =>
    let rest = context_wire_trace wire z a x (context_step wire z a x s) tail in
    let req = context_request z a x s in
    if req = None then rest else oget req :: rest.

lemma context_trace_projects ['w 'z 'a 'x 'm]
    (wire : 'w addressed_state -> address_input -> 'w addressed_state * address_notice)
    (z : ('m,'z) env_reaction) (a : ('m,'a) adv_reaction) (x : ('m,'x) aux_reaction)
    (s : ('w,'z,'a,'x,'m) context_state) steps :
  (foldl (fun st _ => context_step wire z a x st) s steps).`1 =
  foldl (fun st request => (wire st request).`1) s.`1 (context_wire_trace wire z a x s steps).
proof.
elim: steps s => [ | marker rest ih] s //=.
rewrite ih context_wire_projection /project_request.
by case (context_request z a x s = None) => /=.
qed.

lemma context_wire_count ['w 'z 'a 'x 'm]
    (wire : 'w addressed_state -> address_input -> 'w addressed_state * address_notice)
    (z : ('m,'z) env_reaction) (a : ('m,'a) adv_reaction) (x : ('m,'x) aux_reaction)
    (s : ('w,'z,'a,'x,'m) context_state) steps :
  size (context_wire_trace wire z a x s steps) <= size steps.
proof.
elim: steps s => [ | marker rest ih] s //=.
case (context_request z a x s = None) => /= no_request.
- apply (lez_trans (size rest)); first exact (ih _).
  by rewrite lez_addr.
by rewrite lez_add2l; apply ih.
qed.
