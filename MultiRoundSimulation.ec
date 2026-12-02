require import AllCore List Int Distr MultiRound.

(* Activations select public evidence/transition labels. The honest proposer
   chooses its own value. Only Inject can introduce a Byzantine payload. *)
type multi_command = [
  Propose of int & int | Prevote of int & int & int | Precommit of int & int & int |
  Advance of int & int | ObservePoLC of int & int & int | TryDecide of int & int & int |
  Inject of packet | Deliver of int & packet
].

op command_event (c : mr_config) (s : mr_history) (cmd : multi_command) : mr_event =
  with cmd = Propose p r =>
    if is_honest c p then
      let pair = valid_pair c s p in Publish (p,r,0,pair.`1,pair.`2)
    else Idle
  with cmd = Prevote p r v =>
    if is_honest c p then Publish (packet_at p r 1 v) else Idle
  with cmd = Precommit p r v =>
    if is_honest c p then Publish (packet_at p r 2 v) else Idle
  with cmd = Advance p r => Enter p r
  with cmd = ObservePoLC p r v => Remember p r v
  with cmd = TryDecide p r v => Decide p r v
  with cmd = Inject m => if m.`1 \in c.`3 then Publish m else Idle
  with cmd = Deliver p m => Receive p m.

(* Notice tags: 0 rejected, 1 published, 2 delivered, 3 client decision,
   4 startup, 5 entered a round, 6 recognized a PoLC. Bookkeeping notices
   5 and 6 are explicit in this phase's diagnostic scheduler interface. *)
type multi_notice = int * int * int * int * int * int.
op multi_ready : multi_notice = (4,0,0,0,0,0).
op multi_reject : multi_notice = (0,0,0,0,0,0).
op multi_accepted (e : mr_event) : multi_notice =
  with e = Publish m => (1,m.`1,m.`2,m.`3,m.`4,m.`5)
  with e = Receive _ _ => (2,0,0,0,0,0)
  with e = Enter p r => (5,p,r,0,0,0)
  with e = Decide p r v => (3,p,r,0,v,0)
  with e = Remember p r v => (6,p,r,0,v,0)
  with e = CandidateInput _ _ => multi_reject
  with e = Idle => multi_reject.
op multi_report ok e = if ok then multi_accepted e else multi_reject.

op is_publication (e : mr_event) : bool =
  with e = Publish _ => true
  with e = Receive _ _ => false
  with e = Enter _ _ => false
  with e = Decide _ _ _ => false
  with e = Remember _ _ _ => false
  with e = CandidateInput _ _ => false
  with e = Idle => false.

type multi_real_state = mr_history * mr_history.
op multi_initial : multi_real_state = ([],[]).
op registry_guard (c : mr_config) (st : multi_real_state) (e : mr_event) : bool =
  with e = Receive p m => is_honest c p /\ Publish m \in st.`2
  with e = Publish m => publish_ok c st.`1 m
  with e = Enter p r => entry_ok c st.`1 p r
  with e = Decide p r v => decide_ok c st.`1 p r v
  with e = Remember p r v => remember_ok c st.`1 p r v
  with e = CandidateInput p _ => is_honest c p
  with e = Idle => false.

op multi_real_finish (st : multi_real_state) (e : mr_event) ok : multi_real_state * multi_notice =
  let registry = if ok /\ is_publication e then e :: st.`2 else st.`2 in
  ((if ok then e :: st.`1 else st.`1,registry),multi_report ok e).

op multi_real_next c (st : multi_real_state) cmd =
  let e = command_event c st.`1 cmd in
  multi_real_finish st e (registry_guard c st e).

op compatible_decision (v : int) (e : mr_event) : bool =
  with e = Decide _ _ w => v = w
  with e = Publish _ => true
  with e = Receive _ _ => true
  with e = Enter _ _ => true
  with e = Remember _ _ _ => true
  with e = CandidateInput _ _ => true
  with e = Idle => true.
op consistent_output (s : mr_history) (e : mr_event) : bool =
  with e = Decide _ _ v => all (compatible_decision v) s
  with e = Publish _ => true
  with e = Receive _ _ => true
  with e = Enter _ _ => true
  with e = Remember _ _ _ => true
  with e = CandidateInput _ _ => true
  with e = Idle => true.

op multi_ideal_guard c s e = mr_allowed c s e /\ consistent_output s e.
op multi_ideal_finish (s : mr_history) e ok = (if ok then e :: s else s,multi_report ok e).
op multi_ideal_step c s cmd =
  let e = command_event c s cmd in
  multi_ideal_finish s e (multi_ideal_guard c s e).

(* The simulator preserves payloads and changes only their routing. *)
op relay_command (cmd : multi_command) = cmd.
op relay_notice (n : multi_notice) = n.
op multi_ideal_next c s cmd =
  let next = multi_ideal_step c s (relay_command cmd) in
  (next.`1,relay_notice next.`2).

lemma multi_registry_matches c s e :
  registry_guard c (s,filter is_publication s) e = mr_allowed c s e.
proof. case: e => // p m; by rewrite /= mem_filter. qed.

lemma agreement_implies_guard c s e :
  well_configured c => legal_history c s => mr_allowed c s e => consistent_output s e.
proof.
move=> cfg hs; case: e => // p r v ok /=.
apply/allP => d hd; case: d hd => // q t w hw /=.
have fresh : legal_history c (Decide p r v :: s) by change (mr_allowed c s (Decide p r v) /\ legal_history c s); split.
have left : Decide p r v \in (Decide p r v :: s) by rewrite /=.
have right : Decide q t w \in (Decide p r v :: s) by right.
exact (cross_round_agreement c _ p q r t v w cfg fresh left right).
qed.

lemma multi_step_equivalence c s cmd :
  well_configured c => legal_history c s =>
  let e = command_event c s cmd in
  let next = mr_commit c s e in
  let obs = multi_report (mr_allowed c s e) e in
  multi_real_next c (s,filter is_publication s) cmd = ((next,filter is_publication next),obs) /\
  multi_ideal_next c s cmd = (next,obs).
proof.
move=> cfg hs e next obs.
have hw := agreement_implies_guard c s e cfg hs.
rewrite /multi_real_next /multi_ideal_next /relay_command /relay_notice /multi_ideal_step /= -/e.
rewrite multi_registry_matches /multi_real_finish /multi_ideal_finish /multi_ideal_guard /next /mr_commit /obs.
case (mr_allowed c s e) => ok /=; last done.
have -> := hw ok.
by case (is_publication e).
qed.

op multi_interact ['s] (machine : 's -> multi_command -> 's * multi_notice)
    (policy : multi_notice list -> multi_command option) (st : 's * multi_notice list) =
  let action = policy st.`2 in
  if action = None then st
  else let next = machine st.`1 (oget action) in (next.`1,rcons st.`2 next.`2).

op multi_experiment ['s] (machine : 's -> multi_command -> 's * multi_notice)
    (policy : multi_notice list -> multi_command option) budget (initial : 's) =
  (iter budget (multi_interact machine policy) (initial,[multi_ready])).`2.

lemma multi_experiment_equivalence c policy budget :
  well_configured c => 0 <= budget =>
  multi_experiment (multi_real_next c) policy budget multi_initial =
  multi_experiment (multi_ideal_next c) policy budget [].
proof.
move=> cfg bound.
have pair : forall n, 0 <= n => exists s view,
  legal_history c s /\
  iter n (multi_interact (multi_real_next c) policy) (multi_initial,[multi_ready]) =
    ((s,filter is_publication s),view) /\
  iter n (multi_interact (multi_ideal_next c) policy) ([],[multi_ready]) = (s,view).
- elim/intind => [|n hn ih].
  + exists [] [multi_ready].
    by rewrite !iter0 // /multi_initial.
  case: ih => s view [hs [real_n ideal_n]].
  rewrite !iterS // real_n ideal_n /multi_interact /=.
  case (policy view = None) => stopped /=.
  + by exists s view.
  pose cmd := oget (policy view).
  pose e := command_event c s cmd.
  case: (multi_step_equivalence c s cmd cfg hs) => real_step ideal_step.
  exists (mr_commit c s e) (rcons view (multi_report (mr_allowed c s e) e)).
  split; first exact (legal_commit c s e hs).
  by rewrite -/cmd real_step ideal_step.
case: (pair budget bound) => s view [_ [real_run ideal_run]].
by rewrite /multi_experiment real_run ideal_run.
qed.

lemma multi_view_distribution ['a] c (coins : 'a distr) policy budget :
  well_configured c => 0 <= budget =>
  dmap coins (fun tape => multi_experiment (multi_real_next c) (policy tape) budget multi_initial) =
  dmap coins (fun tape => multi_experiment (multi_ideal_next c) (policy tape) budget []).
proof.
move=> cfg bound; apply eq_dmap => tape.
exact (multi_experiment_equivalence c (policy tape) budget cfg bound).
qed.
