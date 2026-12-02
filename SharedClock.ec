require import AllCore Int List Distr MultiRound MultiRoundSimulation.

(* Fixed height per session. Clock access and scheduler traffic have distinct
   constructors, exposed on distinct ports in the EasyUC model. *)
type client_command = [ NewSession of int & mr_config | ReadClock | Tick | SubmitCandidate of bool & int & int & int & int ].
type timer_tag = int * int * int.           (* owner, round, phase *)
type timer_record = timer_tag * int * int * int.  (* tag, generation, start, duration *)
type timer_book = timer_record list * int. (* live timers, next unused generation *)

type local_command = [
  Drive of multi_command | DeliverFrom of int & int & packet |
  Arm of timer_tag | Wake of timer_tag & int | Pulse of int
].
type scheduler_command = [ ReadShared | InSession of int & local_command ].
type global_command = [ ClientInput of client_command | SchedulerInput of scheduler_command ].

type local_notice = [
  Protocol of multi_notice | Armed of timer_tag & int |
  Remaining of timer_tag & int | Stale of timer_tag & int
].
type shared_notice = [
  Refused | SessionReady of int | TimeRead of int | TimeAdvanced of int |
  SessionNotice of int & local_notice | CandidateReceipt of int & int & int & int
].

type 'a session_state = mr_config * 'a * timer_book.
type 'a global_state = int * (int -> 'a session_state option).
op globals_empty ['a] : 'a global_state = (0,fun _ => None).
op empty_timers : timer_book = ([],0).
op rejected = Protocol multi_reject.

op replace_session ['a] (sessions : int -> 'a option) (sid : int) (x : 'a) =
  fun i => if i = sid then Some x else sessions i.

op drop_timer (tag : timer_tag) (book : timer_book) : timer_book =
  (filter (fun (t : timer_record) => t.`1 <> tag) book.`1,book.`2).
op timer_of (tag : timer_tag) (book : timer_book) =
  find (fun (t : timer_record) => t.`1 = tag) book.`1.
op timer_at (tag : timer_tag) (book : timer_book) : timer_record =
  nth (tag,(-1),0,0) book.`1 (timer_of tag book).
op armed (tag : timer_tag) (book : timer_book) =
  timer_of tag book < size book.`1.
op duration (tag : timer_tag) = tag.`2 + tag.`3 + 1.
op timer_span (c : mr_config) (tag : timer_tag) =
  if configured c then (oget c.`5).`2 tag.`2 tag.`3 else duration tag.

(* Each phase starts its own timer only while its protocol guard is relevant.
   The duration is fixed by the model, not supplied by the scheduler. *)
op live_guard (c : mr_config) (s : mr_history) (tag : timer_tag) =
  let (p,r,phase) = tag in
  is_honest c p /\ at_round s p r /\ !has (did_decide p) s /\
  (if phase = 0 then (!configured c \/ p <> proposer c r) /\ !sent s p r 1
   else if phase = 1 then sent s p r 1 /\ !sent s p r 2 /\
     2 * total_weight_mr c < 3 * mixed_weight c s p r 1
   else phase = 2 /\ 2 * total_weight_mr c < 3 * mixed_weight c s p r 2).

op prune (c : mr_config) (s : mr_history) (book : timer_book) : timer_book =
  (filter (fun (t : timer_record) => live_guard c s t.`1) book.`1,book.`2).

(* Opaque tags are scoped by the session router. Receiving a certificate
   can immediately permit nil precommit or high-round catch-up. The ordinary
   timeout paths are only reachable through Wake and its elapsed-time check. *)
op direct_drive (c : mr_config) (s : mr_history) (cmd : multi_command) : bool =
  with cmd = Propose _ _ => true
  with cmd = Prevote _ _ v => v <> nil_value
  with cmd = Precommit p r v => v <> nil_value \/ local_q c s p r 1 nil_value
  with cmd = Advance p r => total_weight_mr c < 3 * mixed_weight c s p r (-1)
  with cmd = ObservePoLC _ _ _ => true
  with cmd = TryDecide _ _ _ => true
  with cmd = Inject _ => true
  with cmd = Deliver _ _ => false.

op expiry_command (tag : timer_tag) =
  if tag.`3 = 0 then Prevote tag.`1 tag.`2 nil_value
  else if tag.`3 = 1 then Precommit tag.`1 tag.`2 nil_value
  else Advance tag.`1 (tag.`2 + 1).

type timing_plan = multi_command option * timer_book * local_notice.

op start_timer (c : mr_config) (s : mr_history) now book tag : timing_plan =
  let span = timer_span c tag in
  if !live_guard c s tag \/ armed tag book \/ span <= 0 then (None,book,rejected)
  else let t = (tag,book.`2,now,span) in
    (None,(t :: book.`1,book.`2 + 1),Armed tag book.`2).

op poll_timer c s now book tag generation : timing_plan =
  let t = timer_at tag book in
  if !live_guard c s tag \/ !armed tag book \/ t.`2 <> generation then
    (None,book,Stale tag generation)
  else if now - t.`3 < t.`4 then (None,book,Remaining tag generation)
  else (Some (expiry_command tag),drop_timer tag book,rejected).

op owner_entry p (e : mr_event) =
  with e = Enter q r => if q = p then Some r else None
  with e = _ => None.

op owner_round (s : mr_history) p =
  with s = [] => 0
  with s = e :: rest =>
    let entry = owner_entry p e in if entry <> None then oget entry else owner_round rest p.

op owner_packet p (e : mr_event) =
  with e = Receive q _ => q = p
  with e = _ => false.
op received_packet (e : mr_event) : packet =
  with e = Receive _ m => m
  with e = _ => (0,0,0,0,-1).

op first_matching ['a] (check : 'a -> bool) (items : 'a list) : 'a option =
  with items = [] => None
  with items = item :: rest => if check item then Some item else first_matching check rest.

op owner_proposal c s p r (m : packet) =
  m.`1 = proposer c r /\ m.`2 = r /\ m.`3 = 0 /\
  (m.`5 = -1 \/ (0 <= m.`5 /\ m.`5 < r /\ local_q c s p m.`5 1 m.`4)).


(* Commands are derived exclusively from the owner's local view. Within
   each class a newer reception is considered first. *)
op owner_commands c (s : mr_history) p : multi_command list =
  let r = owner_round s p in
  let packets = map received_packet (filter (owner_packet p) s) in
  let proposed = filter (owner_proposal c s p r) packets in
  let current = filter (fun (m : packet) => m.`1 = proposer c r /\ m.`2 = r /\ m.`3 = 0) packets in
  map (fun (m : packet) => TryDecide p m.`2 m.`4) (filter (fun (m : packet) => m.`3 = 0) packets) ++
  map (fun (m : packet) => Advance p m.`2) (filter (fun (m : packet) => r < m.`2) packets) ++
  [Propose p r] ++
  map (fun (m : packet) =>
    Prevote p r (if can_prevote c s p r m.`4 m.`5 then m.`4 else nil_value)) proposed ++
  map (fun (m : packet) => Precommit p r m.`4) current ++
  [Precommit p r nil_value] ++
  map (fun (m : packet) => ObservePoLC p r m.`4)
    (filter (fun (m : packet) => known_valid s p <> Some (m.`4,r)) current).

op internal_drive c s (cmd : multi_command) =
  with cmd = Prevote _ _ _ => true
  with cmd = _ => direct_drive c s cmd.

op owner_command_enabled c s (cmd : multi_command) =
  internal_drive c s cmd /\
  mr_allowed c s (command_event c s cmd).

op timer_due now book tag =
  let t = timer_at tag book in armed tag book /\ t.`4 <= now - t.`3.

op owner_timer c s now (book : timer_book) p : timing_plan =
  let r = owner_round s p in
  let live = filter (live_guard c s) [(p,r,0);(p,r,1);(p,r,2)] in
  let due = first_matching (timer_due now book) live in
  let start = first_matching (fun tag => !armed tag book /\ 0 < timer_span c tag) live in
  let waiting = first_matching (fun tag => armed tag book) live in
  if due <> None then
    let tag = oget due in poll_timer c s now book tag (timer_at tag book).`2
  else if start <> None then start_timer c s now book (oget start)
  else if waiting <> None then
    let tag = oget waiting in poll_timer c s now book tag (timer_at tag book).`2
  else (None,book,rejected).

op owner_plan c s now (book : timer_book) p : timing_plan =
  if !is_honest c p then (None,book,rejected)
  else
    let action = first_matching (owner_command_enabled c s) (owner_commands c s p) in
    if action <> None then (action,book,rejected)
    else owner_timer c s now book p.

op corrupt_injection (cmd : multi_command) =
  with cmd = Inject _ => true
  with cmd = _ => false.

op plan (c : mr_config) (s : mr_history) (sid now : int) (book : timer_book)
    (cmd : local_command) : timing_plan =
  with cmd = Drive action =>
    (if (!configured c \/ corrupt_injection action) /\ direct_drive c s action
     then Some action else None,book,rejected)
  with cmd = DeliverFrom source p m =>
    (if source = sid then Some (Deliver p m) else None,book,rejected)
  with cmd = Arm tag =>
    if configured c then (None,book,rejected) else start_timer c s now book tag
  with cmd = Wake tag generation =>
    if configured c then (None,book,rejected) else poll_timer c s now book tag generation
  with cmd = Pulse p =>
    if configured c then owner_plan c s now book p else (None,book,rejected).

op phase_step ['a] (history : 'a -> mr_history)
    (run : mr_config -> 'a -> multi_command -> 'a * multi_notice)
    (sid now : int) (s : 'a session_state) (cmd : local_command) : 'a session_state * local_notice =
  let p = plan s.`1 (history s.`2) sid now s.`3 cmd in
  if p.`1 = None then ((s.`1,s.`2,p.`2),p.`3)
  else
    let n = run s.`1 s.`2 (oget p.`1) in
    ((s.`1,n.`1,prune s.`1 (history n.`1) p.`2),Protocol n.`2).

op route_client ['a] (initial : 'a) (history : 'a -> mr_history)
    (add_input : 'a -> mr_event -> 'a) (g : 'a global_state) (cmd : client_command)
    : 'a global_state * shared_notice =
  with cmd = NewSession sid c =>
    if g.`2 sid = None /\ well_configured c then
      ((g.`1,replace_session g.`2 sid (c,initial,empty_timers)),SessionReady sid)
    else (g,Refused)
  with cmd = ReadClock => (g,TimeRead g.`1)
  with cmd = Tick => ((g.`1 + 1,g.`2),TimeAdvanced (g.`1 + 1))
  with cmd = SubmitCandidate bound sid h p v =>
    let selected = g.`2 sid in
    if selected = None then (g,Refused)
    else let s = oget selected in
      if !(is_honest s.`1 p /\ configured s.`1 = bound) then (g,Refused)
      else
        let index = count (private_input_for p) (history s.`2) in
        let next = (s.`1,add_input s.`2 (CandidateInput p v),s.`3) in
        ((g.`1,replace_session g.`2 sid next),CandidateReceipt sid h p index).
op route_scheduler ['a] (run : int -> int -> 'a session_state -> local_command -> 'a session_state * local_notice)
    (g : 'a global_state) (cmd : scheduler_command) : 'a global_state * shared_notice =
  with cmd = ReadShared => (g,TimeRead g.`1)
  with cmd = InSession sid action =>
    let selected = g.`2 sid in
    if selected = None then (g,Refused)
    else let n = run sid g.`1 (oget selected) action in
      ((g.`1,replace_session g.`2 sid n.`1),SessionNotice sid n.`2).

op shared_step ['a] (initial : 'a) (history : 'a -> mr_history) (add_input : 'a -> mr_event -> 'a)
    (run : int -> int -> 'a session_state -> local_command -> 'a session_state * local_notice)
    (g : 'a global_state) (cmd : global_command) =
  with cmd = ClientInput x => route_client initial history add_input g x
  with cmd = SchedulerInput x => route_scheduler run g x.

op real_history (s : multi_real_state) = s.`1.
op ideal_history (s : mr_history) = s.
op timed_real = phase_step real_history multi_real_next.
op timed_ideal = phase_step ideal_history multi_ideal_next.
op real_add_input (s : multi_real_state) (e : mr_event) : multi_real_state = (e :: s.`1,s.`2).
op ideal_add_input (s : mr_history) (e : mr_event) : mr_history = e :: s.
op shared_real = shared_step multi_initial real_history real_add_input timed_real.
op empty_local : mr_history = [].
op shared_ideal = shared_step empty_local ideal_history ideal_add_input timed_ideal.

(* This is the map used in the simulation relation, not an operation granted
   to the simulator. It reconstructs only the real-side publication index. *)
op lift_session (s : mr_history session_state) : multi_real_state session_state =
  (s.`1,(s.`2,filter is_publication s.`2),s.`3).
op lift_sessions (m : int -> mr_history session_state option) =
  fun sid => omap lift_session (m sid).
op lift_global (g : mr_history global_state) : multi_real_state global_state =
  (g.`1,lift_sessions g.`2).

op legal_sessions (g : mr_history global_state) =
  forall sid s, g.`2 sid = Some s =>
    well_configured s.`1 /\ legal_history s.`1 s.`2.

lemma initial_lift :
  lift_global (globals_empty<:mr_history>) = globals_empty<:multi_real_state>.
proof. by rewrite /lift_global /globals_empty /lift_sessions. qed.

lemma initial_legal : legal_sessions (globals_empty<:mr_history>).
proof. by rewrite /legal_sessions /globals_empty. qed.

lemma lookup_other ['a] (m : int -> 'a option) sid other x :
  other <> sid => replace_session m sid x other = m other.
proof. by rewrite /replace_session /=; case (other = sid). qed.

lemma replace_lift m sid s :
  lift_sessions (replace_session m sid s) = replace_session (lift_sessions m) sid (lift_session s).
proof. apply/fun_ext=> i; by rewrite /replace_session /lift_sessions /=; case (i = sid). qed.

lemma legal_replace (g : mr_history global_state) sid (s : mr_history session_state) now :
  legal_sessions g => well_configured s.`1 => legal_history s.`1 s.`2 =>
  legal_sessions (now,replace_session g.`2 sid s).
proof.
move=> old cfg hs i u; rewrite /replace_session /=.
case (i = sid) => same.
- by rewrite /= => <-.
exact (old i u).
qed.

lemma timed_session_pair (s : mr_history session_state) sid now cmd :
  well_configured s.`1 => legal_history s.`1 s.`2 =>
  let step = timed_ideal sid now s cmd in
  timed_real sid now (lift_session s) cmd = (lift_session step.`1,step.`2) /\
  well_configured step.`1.`1 /\ legal_history step.`1.`1 step.`1.`2.
proof.
case: s => c h b /= cfg hs.
rewrite /timed_real /timed_ideal /phase_step /lift_session /real_history /ideal_history /=.
case: (plan c h sid now b cmd) => request book obs; case: request => [|action] /=.
- by rewrite cfg hs.
case: (multi_step_equivalence c h action cfg hs) => real_ok ideal_ok.
rewrite real_ok ideal_ok /= cfg.
exact (legal_commit c h (command_event c h action) hs).
qed.

lemma shared_step_pair g cmd :
  legal_sessions g =>
  let out = shared_ideal g cmd in
  shared_real (lift_global g) cmd = (lift_global out.`1,out.`2) /\ legal_sessions out.`1.
proof.
move=> valid.
case: cmd => [x|x].
- case: x => [sid c | | |bound sid h p v].
  + rewrite /shared_real /shared_ideal /lift_global /=.
    case _: (g.`2 sid) => [|s] lookup /=.
    * have unmapped : lift_sessions g.`2 sid = None by rewrite /lift_sessions lookup.
      rewrite unmapped /=; case (well_configured c) => cfg /=; last by rewrite valid.
      rewrite replace_lift /lift_session /empty_local /multi_initial /=.
      have empty : legal_history c [] by done.
      exact (legal_replace g sid (c,[],empty_timers) g.`1 valid cfg empty).
    have mapped : lift_sessions g.`2 sid = Some (lift_session s) by rewrite /lift_sessions lookup.
    by rewrite mapped /= valid.
  + by rewrite /shared_real /shared_ideal /= valid.
  + by rewrite /shared_real /shared_ideal /lift_global /= /legal_sessions.
  + rewrite /shared_real /shared_ideal /lift_global /=.
    case _: (g.`2 sid) => [|s] lookup /=.
    * have missing : lift_sessions g.`2 sid = None by rewrite /lift_sessions lookup.
      by rewrite missing /= valid.
    have present : lift_sessions g.`2 sid = Some (lift_session s) by rewrite /lift_sessions lookup.
    rewrite present /= /lift_session /real_history /ideal_history /=.
    case (is_honest s.`1 p /\ configured s.`1 = bound) => owner /=; last by rewrite valid.
    rewrite replace_lift /lift_session /real_add_input /ideal_add_input /=.
    case: (valid sid s lookup) => cfg legal.
    apply (legal_replace g sid (s.`1,CandidateInput p v :: s.`2,s.`3) g.`1 valid cfg).
    case: owner => honest _; by rewrite /= honest legal.
case: x => [|sid cmd].
- by rewrite /shared_real /shared_ideal /= valid.
rewrite /shared_real /shared_ideal /lift_global /=.
case _: (g.`2 sid) => [|s] sid_s /=.
- have absent : lift_sessions g.`2 sid = None by rewrite /lift_sessions sid_s.
  by rewrite absent /= valid.
have present : lift_sessions g.`2 sid = Some (lift_session s) by rewrite /lift_sessions sid_s.
case: (valid sid s sid_s) => cfg hs.
case: (timed_session_pair s sid g.`1 cmd cfg hs) => paired [cfg' hs'].
rewrite present /= paired /= replace_lift.
split => //; exact (legal_replace g sid (timed_ideal sid g.`1 s cmd).`1 g.`1 valid cfg' hs').
qed.

lemma scheduler_cannot_advance ['a] (initial : 'a) history add_input run g cmd :
  (shared_step initial history add_input run g (SchedulerInput cmd)).`1.`1 = g.`1.
proof. case: cmd => // sid action; rewrite /=; by case (g.`2 sid). qed.

lemma tick_preserves_sessions ['a] (initial : 'a) history add_input run g :
  (shared_step initial history add_input run g (ClientInput Tick)).`1 = (g.`1+1,g.`2).
proof. done. qed.

lemma scheduler_preserves_other ['a] (initial : 'a) history add_input run g sid action other :
  other <> sid => (shared_step initial history add_input run g (SchedulerInput (InSession sid action))).`1.`2 other =
                 g.`2 other.
proof. move=> ne; rewrite /=; case (g.`2 sid) => // s /=; exact (lookup_other _ _ _ _ ne). qed.

lemma foreign_delivery_refused c h sid source now book p m :
  source <> sid => plan c h sid now book (DeliverFrom source p m) = (None,book,rejected).
proof. by move=> ne; rewrite /=; case (source = sid). qed.

lemma stale_wakeup_refused c h now book tag generation :
  (timer_at tag book).`2 <> generation =>
  poll_timer c h now book tag generation = (None,book,Stale tag generation).
proof.
move=> ne; rewrite /poll_timer /=.
case ((timer_at tag book).`2 = generation) => eq; first by move: ne; rewrite eq.
by rewrite orbT.
qed.

lemma early_wakeup_preserves_timer c h now book tag generation :
  live_guard c h tag => armed tag book => (timer_at tag book).`2 = generation =>
  now - (timer_at tag book).`3 < (timer_at tag book).`4 =>
  poll_timer c h now book tag generation = (None,book,Remaining tag generation).
proof. by move=> live has_timer same early; rewrite /poll_timer /= live has_timer same /= early. qed.

op shared_interact ['a]
    (step : 'a global_state -> global_command -> 'a global_state * shared_notice)
    (policy : shared_notice list -> global_command option) (s : 'a global_state * shared_notice list) =
  let request = policy s.`2 in
  if request = None then s
  else let out = step s.`1 (oget request) in (out.`1,rcons s.`2 out.`2).

op shared_experiment ['a]
    (step : 'a global_state -> global_command -> 'a global_state * shared_notice)
    (policy : shared_notice list -> global_command option) budget =
  (iter budget (shared_interact step policy) (globals_empty,[])).`2.

lemma shared_experiment_equivalence policy budget :
  0 <= budget => shared_experiment shared_real policy budget = shared_experiment shared_ideal policy budget.
proof.
move=> bound.
have pair : forall n, 0 <= n => exists g view,
  legal_sessions g /\
  iter n (shared_interact shared_real policy) (globals_empty,[]) = (lift_global g,view) /\
  iter n (shared_interact shared_ideal policy) (globals_empty,[]) = (g,view).
- elim/intind => [|n hn ih].
  + exists globals_empty []; by rewrite !iter0 // initial_lift initial_legal.
  case: ih => g view [ok [hr hi]].
  rewrite !iterS // hr hi /shared_interact /=.
  case (policy view = None) => stop /=; first by exists g view.
  pose action := oget (policy view).
  case: (shared_step_pair g action ok) => paired legal.
  exists (shared_ideal g action).`1 (rcons view (shared_ideal g action).`2).
  by rewrite -/action paired /= legal.
case: (pair budget bound) => g view [_ [hr hi]].
by rewrite /shared_experiment hr hi.
qed.

lemma shared_view_distribution ['a] (coins : 'a distr) policy budget :
  0 <= budget =>
  dmap coins (fun tape => shared_experiment shared_real (policy tape) budget) =
  dmap coins (fun tape => shared_experiment shared_ideal (policy tape) budget).
proof.
move=> bound; apply eq_dmap=> tape.
exact (shared_experiment_equivalence (policy tape) budget bound).
qed.

lemma due_wakeup_plans_phase c h now book tag generation :
  live_guard c h tag => armed tag book => (timer_at tag book).`2 = generation =>
  (timer_at tag book).`4 <= now - (timer_at tag book).`3 =>
  poll_timer c h now book tag generation =
    (Some (expiry_command tag),drop_timer tag book,rejected).
proof.
move=> live present same due; rewrite /poll_timer /= live present same /=.
by rewrite Int.lezNgt in due; case (now - (timer_at tag book).`3 < (timer_at tag book).`4).
qed.

lemma scheduler_clock_reply ['a] (initial : 'a) history add_input run g :
  shared_step initial history add_input run g (SchedulerInput ReadShared) = (g,TimeRead g.`1).
proof. done. qed.

lemma client_clock_reply ['a] (initial : 'a) history add_input run g :
  shared_step initial history add_input run g (ClientInput ReadClock) = (g,TimeRead g.`1).
proof. done. qed.

op is_decision_notice (out : local_notice) : bool =
  with out = Protocol n => n.`1 = 3
  with out = Armed _ _ => false
  with out = Remaining _ _ => false
  with out = Stale _ _ => false.
op decision_output (out : shared_notice) : bool =
  with out = SessionNotice _ n => is_decision_notice n
  with out = Refused => false
  with out = SessionReady _ => false
  with out = TimeRead _ => false
  with out = TimeAdvanced _ => false
  with out = CandidateReceipt _ _ _ _ => false.

(* GEXEC is the finite interactive driver projected to an environment's
   final bit in this adapter. The tape may also supply its private input. *)
op abstract_gexec ['a 'w]
    (step : 'w global_state -> global_command -> 'w global_state * shared_notice)
    (coins : 'a distr) (policy : 'a -> shared_notice list -> global_command option)
    (output : 'a -> shared_notice list -> bool) budget : bool distr =
  dmap coins (fun tape => output tape (shared_experiment step (policy tape) budget)).

lemma abstract_gexec_equality ['a] (coins : 'a distr) policy output budget :
  0 <= budget =>
  abstract_gexec shared_real coins policy output budget =
  abstract_gexec shared_ideal coins policy output budget.
proof.
move=> bound; rewrite /abstract_gexec; apply eq_dmap=> tape.
by rewrite (shared_experiment_equivalence (policy tape) budget bound).
qed.

lemma abstract_gexec_true_probability ['a] (coins : 'a distr) policy output budget :
  0 <= budget =>
  mu1 (abstract_gexec shared_real coins policy output budget) true =
  mu1 (abstract_gexec shared_ideal coins policy output budget) true.
proof. by move=> bound; rewrite (abstract_gexec_equality coins policy output budget bound). qed.
