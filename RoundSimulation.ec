require import AllCore List FSet Int Distr StdBigop WeightedQuorum SingleRound.
import Bigint.BIA.

(* The candidate is supplied to each world by the honest leader's client.
   The scheduler receives a receipt with no block contents. *)
type config = int list * (int * int) list * int list * int * int.
type request = int * int * int * int * int.
(* Request tags: 0 = activate(node, action), 1 = inject(origin, phase, block),
   2 = deliver(origin, recipient, phase, block).
   Action codes 0..3 mean propose, prevote, precommit, and decide. *)
type notice = int * int * int * int.
(* Notice tags: 0 = idle/rejected, 1 = publication, 2 = delivered,
   3 = direct decision. A publication carries a block to the scheduler. A decision goes to the client. *)
op idle : notice = (0,0,0,0).
op receipt (c : config) : notice = (4,c.`4,0,0).

op publication (e : event) = e.`1 = 0.
op record_delivery (e : event) = e.`1 = 1.
op requests_decision (e : event) = e.`1 = 2.
op lookup (e : event) = published e.`2 e.`4 e.`5.

(* The final proposal needs no eligibility test here: the protocol guard
   below still validates it. With several proposals, try eligible ones first. *)
op choose_block (eligible : int -> bool) (proposals : history) : int option =
  with proposals = [] => None
  with proposals = e :: rest =>
    if rest = [] || eligible e.`5 then Some e.`5 else choose_block eligible rest.

op event_from_choice (node action : int) (choice : int option) : event =
  with choice = None => (-1,0,0,0,0)
  with choice = Some v => if action = 3 then decision node v else published node action v.

op activation (c : config) (s : history) (node action : int) : event =
  let stake = stake_at c.`2 in
  if !honest c.`1 (oflist c.`3) node then (-1,0,0,0,0)
  else if action = 0 then published node 0 c.`5
  else
    let proposals = filter (fun (e : event) => e = delivered c.`4 node 0 e.`5) s in
    let eligible = if action = 1 then predT
      else fun v => (action = 2 \/ action = 3) /\ enough c.`1 stake s node (action - 1) v in
    event_from_choice node action (choose_block eligible proposals).

op event_for (c : config) (s : history) (r : request) : event =
  if r.`1 = 0 then activation c s r.`2 r.`4
  else if r.`1 = 1 /\ r.`2 \in c.`3 then published r.`2 r.`4 r.`5
  else if r.`1 = 2 then delivered r.`2 r.`3 r.`4 r.`5
  else (-1,0,0,0,0).

op allowed (c : config) (s : history) e =
  enabled c.`1 (stake_at c.`2) (oflist c.`3) (c.`4,c.`5) s e.
op commit (c : config) (s : history) (e : event) = advance (allowed c s e) s e.
op report (ok : bool) (e : event) : notice =
  if !ok then idle
  else if publication e then (1,e.`2,e.`4,e.`5)
  else if requests_decision e then (3,e.`2,0,e.`5)
  else (2,0,0,0).

(* Real world: the authenticated channel maintains its own registry.
   In this abstraction a record handle is the public (origin, phase, block). *)
type real_state = history * history.
op real_initial : real_state = ([],[]).
op real_allowed (c : config) (st : real_state) (e : event) =
  if record_delivery e then
    e.`2 \in c.`1 /\ honest c.`1 (oflist c.`3) e.`3 /\ lookup e \in st.`2
  else allowed c st.`1 e.

op real_finish (st : real_state) (e : event) (ok : bool) : real_state * notice =
  let registry = if ok /\ publication e then e :: st.`2 else st.`2 in
  ((advance ok st.`1 e,registry),report ok e).

op real_next (c : config) (st : real_state) (r : request) : real_state * notice =
  let e = event_for c st.`1 r in
  real_finish st e (real_allowed c st e).

(* Ideal world: the functionality authenticates records from its own history
   and additionally gates a decision on consistency with earlier outputs.
   The simulator relays the scheduler's request and public notice. Neither
   relay reads the candidate, the history, or the channel registry. *)
op simulator_command (r : request) = (r.`1,r.`2,r.`3,r.`4,r.`5).
op simulator_notice (n : notice) = (n.`1,n.`2,n.`3,n.`4).
op output_guard (s : history) (e : event) =
  !requests_decision e \/ all (fun d => !requests_decision d \/ d.`5 = e.`5) s.
op ideal_allowed (c : config) (s : history) (e : event) =
  allowed c s e /\ output_guard s e.
op ideal_finish (s : history) (e : event) (ok : bool) : history * notice =
  (advance ok s e,report ok e).

op ideal_step (c : config) (s : history) (command : request) : history * notice =
  let e = event_for c s command in
  ideal_finish s e (ideal_allowed c s e).

op ideal_next (c : config) (s : history) (r : request) : history * notice =
  let next = ideal_step c s (simulator_command r) in
  (next.`1,simulator_notice next.`2).

lemma simulator_command_id r : simulator_command r = r.
proof. by case: r. qed.

lemma simulator_notice_id n : simulator_notice n = n.
proof. by case: n. qed.

lemma channel_matches c s e :
  real_allowed c (s,filter publication s) e = allowed c s e.
proof.
rewrite /real_allowed /record_delivery /=.
case (e.`1 = 1) => he //=.
case: e he => k i p phase v /= ->.
by rewrite /lookup mem_filter /publication /allowed /enabled /= /published.
qed.

lemma decision_shape c s e :
  requests_decision e => allowed c s e => e = decision e.`2 e.`5.
proof.
case: e => k i p phase v.
rewrite /requests_decision /= => ->.
rewrite /allowed /enabled /decision /=.
by move=> [_ [-> [-> _]]].
qed.

lemma guard_unreachable (c : config) past e :
  configured c.`1 c.`2 c.`3 c.`4 =>
  let s = foldl (commit c) empty_history past in
  allowed c s e => output_guard s e.
proof.
move=> cfg s ok; rewrite /output_guard.
case (requests_decision e) => de //=.
apply/allP => d hd /=.
case (requests_decision d) => dd //=.
have dec_e := decision_shape c s e de ok.
have loop : forall xs t, (d \in t => d = decision d.`2 d.`5) =>
    d \in foldl (commit c) t xs => d = decision d.`2 d.`5.
- elim=> [|x xs ih] //= t ht.
  apply ih; rewrite /commit /advance.
  case (allowed c t x) => hx //=.
  move=> [eq|hin]; last exact (ht hin).
  by move: hx; rewrite -eq => hx; exact (decision_shape c t d dd hx).
have dec_d : d = decision d.`2 d.`5.
- apply (loop past empty_history _ hd).
  by rewrite /empty_history.
have reach : foldl (commit c) empty_history (rcons past e) = e :: s.
- by rewrite foldl_rcons -/s /commit /advance ok.
apply (configured_agreement c.`1 c.`2 c.`3 c.`4 c.`5 (rcons past e)
  d.`2 e.`2 d.`5 e.`5 cfg); rewrite -/commit reach.
- rewrite -dec_d; by right.
by rewrite -dec_e; left.
qed.

lemma round_step_equivalence (c : config) past r :
  configured c.`1 c.`2 c.`3 c.`4 =>
  let s = foldl (commit c) empty_history past in
  let e = event_for c s r in
  let t = commit c s e in
  let n = report (allowed c s e) e in
  real_next c (s,filter publication s) r = ((t,filter publication t),n) /\
  ideal_next c s r = (t,n).
proof.
move=> cfg s e t n.
have hg : allowed c s e => output_guard s e by exact (guard_unreachable c past e cfg).
rewrite /real_next /ideal_next /ideal_step simulator_command_id /= -/e.
rewrite simulator_notice_id channel_matches /real_finish /ideal_finish /ideal_allowed /t /commit /n.
case (allowed c s e) => ok /=.
- have -> := hg ok.
  rewrite /advance /=.
  by case (publication e).
by rewrite /advance.
qed.

(* The policy can react to the complete public transcript and stop at any point.
   Its private inputs and the random tapes of environment/attacker are fixed
   outside this deterministic runner. The theorem quantifies over all policies,
   so coupling equal tapes yields the same distribution whenever tapes are sampled
   identically in these two experiments. *)
op interact ['s] (step_world : 's -> request -> 's * notice)
    (policy : notice list -> request option) (st : 's * notice list) : 's * notice list =
  let choice = policy st.`2 in
  if choice = None then st
  else
    let next = step_world st.`1 (oget choice) in
    (next.`1,rcons st.`2 next.`2).

op experiment ['s] (step_world : 's -> request -> 's * notice)
    (policy : notice list -> request option) (budget : int) (initial : 's)
    (view : notice list) : notice list =
  (iter budget (interact step_world policy) (initial,view)).`2.

lemma round_experiment_equivalence (c : config) policy budget :
  configured c.`1 c.`2 c.`3 c.`4 => 0 <= budget =>
  experiment (real_next c) policy budget real_initial [receipt c] =
  experiment (ideal_next c) policy budget empty_history [receipt c].
proof.
move=> cfg ge0.
have paired : forall n, 0 <= n => exists past view,
  let s = foldl (commit c) empty_history past in
  iter n (interact (real_next c) policy) (real_initial,[receipt c]) =
    ((s,filter publication s),view) /\
  iter n (interact (ideal_next c) policy) (empty_history,[receipt c]) = (s,view).
- elim/intind => [|n hn ih].
  + exists [] [receipt c].
    by rewrite !iter0 // /real_initial /empty_history.
  case: ih => past view [real_n ideal_n].
  rewrite !iterS // real_n ideal_n /interact /=.
  case (policy view = None) => stop /=.
  + by exists past view.
  pose s := foldl (commit c) empty_history past.
  pose r := oget (policy view).
  case: (round_step_equivalence c past r cfg) => real_next_ok ideal_next_ok.
  exists (rcons past (event_for c s r))
    (rcons view (report (allowed c s (event_for c s r)) (event_for c s r))).
  by rewrite foldl_rcons -/s -/r real_next_ok ideal_next_ok.
case: (paired budget ge0) => past view [real_run ideal_run].
by rewrite /experiment real_run ideal_run.
qed.

lemma round_view_distribution ['a] (c : config) (coins : 'a distr) policy budget :
  configured c.`1 c.`2 c.`3 c.`4 => 0 <= budget =>
  dmap coins (fun tape =>
    experiment (real_next c) (policy tape) budget real_initial [receipt c]) =
  dmap coins (fun tape =>
    experiment (ideal_next c) (policy tape) budget empty_history [receipt c]).
proof.
move=> cfg ge0; apply eq_dmap => tape.
exact (round_experiment_equivalence c (policy tape) budget cfg ge0).
qed.

(* Rewrite rules used to evaluate closed transitions in the UC interpreter. *)
lemma eval_choose_empty eligible : choose_block eligible [] = None.
proof. done. qed.

lemma eval_choose_cons eligible e rest :
  choose_block eligible (e :: rest) =
    (if rest = [] || eligible e.`5 then Some e.`5 else choose_block eligible rest).
proof. done. qed.

lemma eval_real_initial : real_initial = (([],[])).
proof. by rewrite /real_initial. qed.

lemma eval_receipt (c : config): receipt c = ((4,c.`4,0,0)).
proof. by rewrite /receipt. qed.

lemma eval_idle : idle = ((0,0,0,0)).
proof. by rewrite /idle. qed.

lemma eval_publication (e : event): publication e = (e.`1 = 0).
proof. by rewrite /publication. qed.

lemma eval_requests_decision (e : event): requests_decision e = (e.`1 = 2).
proof. by rewrite /requests_decision. qed.

lemma eval_record_delivery (e : event): record_delivery e = (e.`1 = 1).
proof. by rewrite /record_delivery. qed.

lemma eval_lookup (e : event): lookup e = (published e.`2 e.`4 e.`5).
proof. by rewrite /lookup. qed.

lemma eval_choice_empty node action :
  event_from_choice node action None = (-1,0,0,0,0).
proof. done. qed.

lemma eval_choice_some node action v :
  event_from_choice node action (Some v) =
    (if action = 3 then decision node v else published node action v).
proof. done. qed.

lemma eval_activation c s node action :
  activation c s node action = (let stake = stake_at c.`2 in
  if !honest c.`1 (oflist c.`3) node then (-1,0,0,0,0)
  else if action = 0 then published node 0 c.`5
  else
    let proposals = filter (fun (e : event) => e = delivered c.`4 node 0 e.`5) s in
    let eligible = if action = 1 then predT
      else fun v => (action = 2 \/ action = 3) /\ enough c.`1 stake s node (action - 1) v in
    event_from_choice node action (choose_block eligible proposals)).
proof. by rewrite /activation. qed.

lemma eval_event_for c s r :
  event_for c s r = (if r.`1 = 0 then activation c s r.`2 r.`4
  else if r.`1 = 1 /\ r.`2 \in c.`3 then published r.`2 r.`4 r.`5
  else if r.`1 = 2 then delivered r.`2 r.`3 r.`4 r.`5
  else (-1,0,0,0,0)).
proof. by rewrite /event_for. qed.

lemma eval_allowed c s e :
  allowed c s e = enabled c.`1 (stake_at c.`2) (oflist c.`3) (c.`4,c.`5) s e.
proof. by rewrite /allowed. qed.

lemma eval_report ok e :
  report ok e = (if !ok then idle
  else if publication e then (1,e.`2,e.`4,e.`5)
  else if requests_decision e then (3,e.`2,0,e.`5)
  else (2,0,0,0)).
proof. by rewrite /report. qed.

lemma eval_real_allowed (c : config) (st : real_state) (e : event) :
  real_allowed c st e =
    (if record_delivery e then
       e.`2 \in c.`1 /\ honest c.`1 (oflist c.`3) e.`3 /\ lookup e \in st.`2
     else allowed c st.`1 e).
proof. by rewrite /real_allowed. qed.

lemma eval_real_finish st e ok :
  real_finish st e ok =
    (let registry = if ok /\ publication e then e :: st.`2 else st.`2 in
     ((advance ok st.`1 e,registry),report ok e)).
proof. by rewrite /real_finish. qed.

lemma eval_output_guard s e :
  output_guard s e = (!requests_decision e \/ all (fun d => !requests_decision d \/ d.`5 = e.`5) s).
proof. by rewrite /output_guard. qed.

lemma eval_ideal_allowed c s e :
  ideal_allowed c s e = (allowed c s e /\ output_guard s e).
proof. by rewrite /ideal_allowed. qed.

lemma eval_ideal_finish s e ok :
  ideal_finish s e ok = (advance ok s e,report ok e).
proof. by rewrite /ideal_finish. qed.

(* For concrete interpreter traces, evaluate tallies as a single scan of
   validator IDs. The proved rewrite avoids constructing finite sets. *)
op scan_weight (ids : int list) (stake : int -> int) (keep : int -> bool) : int =
  with ids = [] => 0
  with ids = i :: rest => (if keep i then stake i else 0) + scan_weight rest stake keep.

lemma scan_weight_big ids stake keep : scan_weight ids stake keep = big keep stake ids.
proof.
elim: ids => [|i rest ih]; first by rewrite big_nil.
rewrite big_cons -ih /=.
by case (keep i).
qed.

lemma eval_scan_empty stake keep : scan_weight [] stake keep = 0.
proof. done. qed.

lemma eval_scan_cons i rest stake keep :
  scan_weight (i :: rest) stake keep = (if keep i then stake i else 0) + scan_weight rest stake keep.
proof. done. qed.

lemma eval_enough_fast ids stake s node phase block :
  enough ids stake s node phase block =
    (2 * scan_weight ids stake predT <
     3 * scan_weight ids stake (fun i => delivered i node phase block \in s)).
proof.
rewrite /enough /total /tally /weight !scan_weight_big.
have -> : big (mem (voters ids s node phase block)) stake ids =
          big (fun i => delivered i node phase block \in s) stake ids.
- apply congr_big_seq.
  + by move=> i hi; rewrite votersP hi.
  by move=> i.
done.
qed.

hint rewrite simulation_eval :
  eval_real_initial eval_receipt eval_idle eval_publication eval_requests_decision
  eval_record_delivery eval_lookup eval_choose_empty eval_choose_cons
  eval_choice_empty eval_choice_some eval_activation
  eval_event_for eval_allowed eval_report eval_real_allowed eval_real_finish
  eval_output_guard eval_ideal_allowed eval_ideal_finish
  eval_scan_empty eval_scan_cons eval_enough_fast simulator_command_id simulator_notice_id.
