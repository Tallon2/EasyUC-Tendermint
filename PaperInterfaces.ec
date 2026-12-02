require import AllCore Int List Distr MultiRound MultiRoundSimulation SharedClock AddressedGExec ContextGExec.

lemma configured_drive_is_injection c s sid now book cmd :
  configured c => !corrupt_injection cmd =>
  plan c s sid now book (Drive cmd) = (None,book,rejected).
proof. by move=> mode; rewrite /= mode /=; case (corrupt_injection cmd). qed.

lemma configured_rejects_manual_timers c s sid now book tag generation :
  configured c =>
  plan c s sid now book (Arm tag) = (None,book,rejected) /\
  plan c s sid now book (Wake tag generation) = (None,book,rejected).
proof. by move=> mode; rewrite /= mode. qed.

lemma configured_pulse_uses_owner c s sid now book p :
  configured c => plan c s sid now book (Pulse p) = owner_plan c s now book p.
proof. by move=> mode; rewrite /= mode. qed.

lemma selected_rule_enabled ['a] (accepts : 'a -> bool) items (item : 'a) :
  first_matching accepts items = Some item => item \in items /\ accepts item.
proof.
elim: items => [|x xs ih] //=.
case (accepts x) => matched /=.
- by move=> <-; rewrite matched.
by move=> selected; case: (ih selected) => -> ->; rewrite orbT.
qed.

lemma owner_command_passes_guard c s p cmd :
  first_matching (owner_command_enabled c s) (owner_commands c s p) = Some cmd =>
  mr_allowed c s (command_event c s cmd).
proof.
move=> selected.
by case: (selected_rule_enabled _ _ _ selected) => _ [_ allowed].
qed.

lemma parameterized_timer_start c s now book tag :
  configured c => live_guard c s tag => !armed tag book =>
  0 < (oget c.`5).`2 tag.`2 tag.`3 =>
  start_timer c s now book tag =
  (None,((tag,book.`2,now,(oget c.`5).`2 tag.`2 tag.`3) :: book.`1,book.`2+1),
   Armed tag book.`2).
proof.
move=> mode live; rewrite /start_timer /timer_span mode /= live /=.
case (armed tag book) => //=.
by case ((oget c.`5).`2 tag.`2 tag.`3 <= 0); rewrite // ltzNge => ->.
qed.

lemma invalid_block_cannot_decide c s p r v :
  !valid_block c v => !mr_allowed c s (Decide p r v).
proof. by rewrite /= /decide_ok; case (valid_block c v); rewrite // andbF. qed.

lemma bound_input_resolves books caller sid h v :
  correct_input_height books (SubmitFrom caller sid h v) =>
  underlying books (Environment (SubmitFrom caller sid h v)) =
  Some (ClientInput (SubmitCandidate true sid h caller.`3 v)).
proof. by move=> scope; move: scope; rewrite /= => ->. qed.

lemma foreign_input_port_refused (s : mr_history addressed_state) (caller : application_port) sid h v :
  caller.`1 <> sid \/ caller.`2 <> h =>
  addressed_ideal s (Environment (SubmitFrom caller sid h v)) = (s,Denied).
proof.
case: s => g books; rewrite /addressed_ideal /addressed_step /=.
case (caller.`1 = sid) => //= eq.
by case (caller.`2 = h).
qed.

lemma bound_receipt_hides_value (s : mr_history addressed_state) caller sid h v w :
  (addressed_ideal s (Environment (SubmitFrom caller sid h v))).`2 =
  (addressed_ideal s (Environment (SubmitFrom caller sid h w))).`2.
proof.
rewrite /addressed_ideal /addressed_step /=.
case (caller.`1 = sid /\ caller.`2 = h /\ open_height_matches s.`2 sid h) => //= _.
rewrite /shared_ideal /=; case (s.`1.`2 sid) => //= info.
by case (is_honest info.`1 caller.`3 /\ configured info.`1 = true).
qed.

(* Timestamp, session, height, local holder, original packet, delivered.
   An offer is recorded once per original publication. A forward does not
   introduce a new original packet. A receipt by a new holder is recorded. *)
type service_mark = int * int * int * int * packet * bool.
op published_mark now (out : address_notice) : service_mark list =
  with out = Announced es =>
    if es = [] then [] else
      let e = head ((0,0,0),dummy_packet) es in
      [(now,e.`1.`1,e.`1.`2,e.`2.`2.`1,e.`2.`2,false)]
  with out = _ => [].

op delivered_mark (books : address_map) now sid h p id (out : address_notice) : service_mark list =
  if out <> Wrapped (SessionNotice sid (Protocol (2,0,0,0,0,0))) then []
  else let book = books sid in
    if book = None then []
    else let payload = lookup_delivery sid h p (oget book) id in
      if payload = None then [] else [(now,sid,h,p,oget payload,true)].

op schedule_marks (books : address_map) now (cmd : address_schedule) out : service_mark list =
  with cmd = Activate _ _ => published_mark now out
  with cmd = DeliverId sid h p id => delivered_mark books now sid h p id out
  with cmd = _ => [].

op service_marks (books : address_map) now (cmd : address_input) out : service_mark list =
  with cmd = Schedule sched => schedule_marks books now sched out
  with cmd = Environment _ => [].

op service_trace ['w]
    (wire : 'w addressed_state -> address_input -> 'w addressed_state * address_notice)
    (s : 'w addressed_state) (requests : address_input list) : service_mark list =
  with requests = [] => []
  with requests = q :: rest =>
    let out = wire s q in
    service_marks s.`2 s.`1.`1 q out.`2 ++ service_trace wire out.`1 rest.

lemma service_trace_pair (s : mr_history addressed_state) requests :
  legal_sessions s.`1 =>
  service_trace addressed_real (lift_addressed s) requests = service_trace addressed_ideal s requests.
proof.
elim: requests s => [|q rest ih] //= s legal.
case: (addressed_step_pair s q legal) => paired good.
rewrite paired.
by rewrite /= (ih (addressed_ideal s q).`1 good).
qed.

op deadline gst lag t = max t gst + lag.
op covers (event : service_mark) p due (arrival : service_mark) =
  arrival.`6 /\ arrival.`1 <= due /\ arrival.`2 = event.`2 /\
  arrival.`3 = event.`3 /\ arrival.`4 = p /\ arrival.`5 = event.`5.

(* Obligations that are already due at the observed horizon. This is a
   liveness premise on a trace, never a permission or gate for a local call. *)
op gossip_obligation (honest : int -> int -> int list) gst lag horizon
    (trace : service_mark list) (event : service_mark) =
  let due = deadline gst lag event.`1 in
  let participants = honest event.`2 event.`3 in
  if event.`4 \in participants /\ due <= horizon then
    all (fun p => has (covers event p due) trace) participants
  else true.

op gossip_prefix honest gst lag horizon (trace : service_mark list) =
  all (gossip_obligation honest gst lag horizon trace) trace.

lemma service_admissibility_pair (s : mr_history addressed_state) requests honest gst lag horizon :
  legal_sessions s.`1 =>
  gossip_prefix honest gst lag horizon (service_trace addressed_real (lift_addressed s) requests) =
  gossip_prefix honest gst lag horizon (service_trace addressed_ideal s requests).
proof. by move=> legal; rewrite (service_trace_pair s requests legal). qed.

lemma paper_interface_gexec ['t 'm 'z 'a 'x] (coins : 't distr)
    (initialize : 't -> 'z * 'a * (int -> 'x))
    (z : ('m,'z) env_reaction) (a : ('m,'a) adv_reaction) (x : ('m,'x) aux_reaction) budget :
  0 <= budget =>
  real_context_gexec coins initialize z a x budget =
  ideal_context_gexec coins initialize z a x budget.
proof. exact (context_gexec_distribution coins initialize z a x budget). qed.
