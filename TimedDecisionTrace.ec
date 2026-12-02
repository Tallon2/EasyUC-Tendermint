require import AllCore Int List.
require import MultiRound MultiRoundSimulation SharedClock AddressedGExec PaperInterfaces PostGSTLiveness.

(* Reference time, session, height, validator, round, and value. *)
type decision_mark = int * int * int * int * int * int.

op record_decision (books : address_map) now (out : shared_notice) : decision_mark list =
  with out = SessionNotice sid notice =>
    let n = protocol_notice notice in
    let book = books sid in
    if n.`1 = 3 /\ book <> None then [(now,sid,(oget book).`1,n.`2,n.`3,n.`5)] else []
  with out = _ => [].

op decision_marks (books : address_map) now (out : address_notice) : decision_mark list =
  with out = Wrapped notice => record_decision books now notice
  with out = _ => [].

op decision_trace ['w]
    (wire : 'w addressed_state -> address_input -> 'w addressed_state * address_notice)
    (state : 'w addressed_state) (requests : address_input list) : decision_mark list =
  with requests = [] => []
  with requests = req :: rest =>
    let out = wire state req in
    decision_marks state.`2 state.`1.`1 out.`2 ++ decision_trace wire out.`1 rest.

lemma decision_trace_pair (s : mr_history addressed_state) requests :
  legal_sessions s.`1 =>
  decision_trace addressed_real (lift_addressed s) requests = decision_trace addressed_ideal s requests.
proof.
elim: requests s => [|q rest ih] //= s legal.
case: (addressed_step_pair s q legal) => paired good.
rewrite paired.
by rewrite /= (ih (addressed_ideal s q).`1 good).
qed.

op decision_by sid height p due (m : decision_mark) =
  m.`1 <= due /\ m.`2 = sid /\ m.`3 = height /\ m.`4 = p.
op all_decided_by (honest : int list) sid height (trace : decision_mark list) due =
  all (fun p => has (decision_by sid height p due) trace) honest.

lemma decisions_are_monotone honest sid height trace :
  later (all_decided_by honest sid height trace).
proof.
move=> a b ab /allP finished; apply/allP=> p hp.
case/hasP: (finished p hp) => m [present [on_time [session [ht validator]]]].
apply/hasP; exists m; rewrite present /decision_by session ht validator /=.
exact (lez_trans a _ _ on_time ab).
qed.

(* From the measured finite-prefix gossip condition to a same-session receipt
   at the post-GST deadline. Reaching a quorum-triggered local rule still
   requires enough such receipts and a timely honest activation. *)
lemma post_gst_delivery (honest : int -> int -> int list) gst d horizon trace (event : service_mark) p :
  gossip_prefix honest gst d horizon trace =>
  event \in trace => event.`4 \in honest event.`2 event.`3 =>
  p \in honest event.`2 event.`3 =>
  gst <= event.`1 => event.`1+d <= horizon =>
  has (covers event p (event.`1+d)) trace.
proof.
move=> /allP gossip observed owner participant after due.
move: (gossip event observed); rewrite /gossip_obligation /deadline /= (lez_maxl _ _ after) owner due /=.
by move/allP=> served; exact (served p participant).
qed.

lemma schedule_post_gst_bound (s : mr_history addressed_state) requests honest sid height
    (entry : int -> time_claim) (certificate : time_claim)
    (failures : int -> failure_milestones) (success : success_milestones)
    p d gst r t horizon good :
  let ideal_log = decision_trace addressed_ideal s requests in
  let completed = all_decided_by honest sid height ideal_log in
  legal_sessions s.`1 => honest <> [] =>
  gst < t => 0 < r => 0 <= good <= horizon => 0 <= d =>
  (forall j, 0 <= j => 0 <= fail_cost p d (r+j)) =>
  (forall j, 0 <= j => d <= success_cost p d (r+j)) =>
  (forall i j, 0 <= i <= j => success_cost p d (r+i) <= success_cost p d (r+j)) =>
  (forall i, later (entry i)) => later certificate => entry r t =>
  (forall j, 0 <= j < good =>
    failure_contract p d (r+j) (entry (r+j))
      (fun u => entry (r+j+1) u \/ certificate u) (failures j)) =>
  (forall at_time, certificate at_time => completed (at_time+d)) =>
  success_contract p d (r+good) (entry (r+good)) completed success =>
  let bound = t + failed_prefix (fail_cost p d) r horizon + success_cost p d (r+horizon) in
  completed bound /\
  all_decided_by honest sid height (decision_trace addressed_real (lift_addressed s) requests) bound.
proof.
move=> ideal_log completed legal _ after fresh good_range d0 costs tail growth enter_mono cert_mono start failure spread successful bound.
have finish := post_gst_from_services entry certificate completed failures success p d gst r t horizon good
  after fresh good_range d0 costs tail growth enter_mono cert_mono
  (decisions_are_monotone honest sid height ideal_log) start failure spread successful.
by rewrite (decision_trace_pair s requests legal); split.
qed.

(* A proposal and its supporting votes can be passed as a bundle of
   authenticated original marks. Each must have been seen by an honest
   holder by [known]. The statement also covers pre-GST receipt times. *)
op evidence_seen_by (trace : service_mark list) p due (bundle : service_mark list) =
  all (fun event => has (covers event p due) trace) bundle.

lemma gossip_delivers_evidence (honest : int -> int -> int list) gst d horizon trace bundle p known :
  gossip_prefix honest gst d horizon trace => gst <= known => known+d <= horizon =>
  (forall (e : service_mark), e \in bundle =>
    e \in trace /\ e.`1 <= known /\
    e.`4 \in honest e.`2 e.`3 /\ p \in honest e.`2 e.`3) =>
  evidence_seen_by trace p (known+d) bundle.
proof.
move=> /allP gossip after observed eligible; apply/allP=> e in_bundle.
case: (eligible e in_bundle) => exists_in [when [source target]].
have max_known : max e.`1 gst <= known.
- rewrite /max; by case (e.`1 < gst).
have by_known : deadline gst d e.`1 <= known+d by rewrite /deadline lez_add2r.
have by_horizon := lez_trans (known+d) _ _ by_known observed.
move: (gossip e exists_in); rewrite /gossip_obligation /= source by_horizon /=.
move/allP=> satisfied.
case/hasP: (satisfied p target) => arrival [member [recorded [on_time scope]]].
apply/hasP; exists arrival; rewrite member /covers recorded /=.
split; last exact scope.
exact (lez_trans (deadline gst d e.`1) _ _ on_time by_known).
qed.
