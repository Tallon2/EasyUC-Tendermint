require import AllCore List Int IntDiv FSet StdBigop StdOrder WeightedQuorum SingleRound.
require RoundSimulation.
import Bigint.BIA IntOrder.

(* One height; -1 is nil and also the marker for a proposal without PoLC.
   Packet fields: origin, round, phase (0/1/2), value, proposal valid-round. *)
(* Validity, exact timeout by (round, phase), proposer by round. *)
type height_policy = (int -> bool) * (int -> int -> int) * (int -> int).
type mr_config = int list * (int * int) list * int list * int * height_policy option.
op legacy_config (validators : int list) (weights : (int * int) list)
    (corrupted : int list) (candidate : int) : mr_config =
  (validators,weights,corrupted,candidate,None).
type packet = int * int * int * int * int.
type mr_event = [
  Publish of packet | Receive of int & packet | Enter of int & int |
  Decide of int & int & int | Remember of int & int & int | CandidateInput of int & int | Idle
].
type mr_history = mr_event list.

op nil_value = -1.
op packet_at (i r k v : int) : packet = (i,r,k,v,-1).
op configured (c : mr_config) = c.`5 <> None.
op proposer (c : mr_config) (r : int) =
  if configured c then (oget c.`5).`3 r
  else nth 0 c.`1 (r %% size c.`1).
op valid_block (c : mr_config) (v : int) =
  0 <= v /\ (!configured c \/ (oget c.`5).`1 v).
op static_bad (c : mr_config) = oflist c.`3.
op is_honest (c : mr_config) i = i \in c.`1 /\ ! (i \in c.`3).
op tally_weight (c : mr_config) (test : int -> bool) =
  RoundSimulation.scan_weight c.`1 (stake_at c.`2) test.
op total_weight_mr c = tally_weight c predT.
op enough_weight (c : mr_config) (test : int -> bool) =
  2 * total_weight_mr c < 3 * tally_weight c test.
op well_configured (c : mr_config) =
  uniq c.`1 /\ proposer c 0 \in c.`1 /\ all (fun i => i \in c.`1) c.`3 /\
  all (fun i => 0 < stake_at c.`2 i) c.`1 /\
  3 * tally_weight c (fun i => i \in c.`3) < total_weight_mr c.

op published_votes (c : mr_config) (s : mr_history) r k v =
  oflist (filter (fun i => Publish (packet_at i r k v) \in s) c.`1).
op received_votes (c : mr_config) (s : mr_history) p r k v =
  oflist (filter (fun i => Receive p (packet_at i r k v) \in s) c.`1).
op has_q (c : mr_config) q = quorum c.`1 (stake_at c.`2) q.
op local_q (c : mr_config) (s : mr_history) p r k v =
  enough_weight c (fun i => Receive p (packet_at i r k v) \in s).
op public_q c s r k v = has_q c (published_votes c s r k v).

op received_in (p r k i : int) (e : mr_event) : bool =
  with e = Receive q m => q = p /\ m.`1 = i /\ m.`2 = r /\ (k = -1 \/ m.`3 = k)
  with e = Publish _ => false
  with e = Enter _ _ => false
  with e = Decide _ _ _ => false
  with e = Remember _ _ _ => false
  with e = CandidateInput _ _ => false
  with e = Idle => false.
op mixed_weight c (s : mr_history) p r k =
  tally_weight c (fun i => has (received_in p r k i) s).

op entry_at_most (i r : int) (e : mr_event) : bool =
  with e = Enter p t => p <> i \/ t <= r
  with e = Publish _ => true
  with e = Receive _ _ => true
  with e = Decide _ _ _ => true
  with e = Remember _ _ _ => true
  with e = CandidateInput _ _ => true
  with e = Idle => true.
op entered (s : mr_history) i r = r = 0 \/ Enter i r \in s.
op at_round (s : mr_history) i r =
  0 <= r /\ entered s i r /\ all (entry_at_most i r) s.
op newer (s : mr_history) i r = 0 < r /\ all (entry_at_most i (r - 1)) s.

op sent_here (i r k : int) (e : mr_event) : bool =
  with e = Publish m => m.`1 = i /\ m.`2 = r /\ m.`3 = k
  with e = Receive _ _ => false
  with e = Enter _ _ => false
  with e = Decide _ _ _ => false
  with e = Remember _ _ _ => false
  with e = CandidateInput _ _ => false
  with e = Idle => false.
op sent (s : mr_history) i r k = has (sent_here i r k) s.

op wellformed_proposal_evidence (r vr : int) = vr = -1 \/ (0 <= vr /\ vr < r).

op proposal_received (p i r v : int) (e : mr_event) : bool =
  with e = Receive q m =>
    p = q /\ m.`1 = i /\ m.`2 = r /\ m.`3 = 0 /\ m.`4 = v /\
    wellformed_proposal_evidence r m.`5
  with e = Publish _ => false
  with e = Enter _ _ => false
  with e = Decide _ _ _ => false
  with e = Remember _ _ _ => false
  with e = CandidateInput _ _ => false
  with e = Idle => false.
op heard_proposal c s p r v = has (proposal_received p (proposer c r) r v) s.
op did_decide (i : int) (e : mr_event) : bool =
  with e = Decide p _ _ => i = p
  with e = Publish _ => false
  with e = Receive _ _ => false
  with e = Enter _ _ => false
  with e = Remember _ _ _ => false
  with e = CandidateInput _ _ => false
  with e = Idle => false.

(* The history form of the lock rule checks every conflicting old block lock.
   It is superseded either by the proposal's certified valid-round or by a
   strictly newer local lock on the proposed value. The latest conflicting
   lock cannot be superseded by an older matching lock. Nil never creates a
   lock. Authorship and the current-round check establish the order of locks. *)
op superseding_lock (i old r v : int) (e : mr_event) : bool =
  with e = Publish m =>
    m.`1 = i /\ m.`3 = 2 /\ old < m.`2 /\ m.`2 < r /\ m.`4 = v /\ m.`5 = -1
  with e = Receive _ _ => false
  with e = Enter _ _ => false
  with e = Decide _ _ _ => false
  with e = Remember _ _ _ => false
  with e = CandidateInput _ _ => false
  with e = Idle => false.
op respects_lock (s : mr_history) (i r v vr : int) (e : mr_event) : bool =
  with e = Publish m =>
    if m.`1 = i /\ m.`3 = 2 /\ 0 <= m.`4 /\ m.`4 <> v then
      (0 <= vr /\ m.`2 <= vr) \/ has (superseding_lock i m.`2 r v) s
    else true
  with e = Receive _ _ => true
  with e = Enter _ _ => true
  with e = Decide _ _ _ => true
  with e = Remember _ _ _ => true
  with e = CandidateInput _ _ => true
  with e = Idle => true.
op can_prevote (c : mr_config) (s : mr_history) i r v vr =
  valid_block c v /\ Receive i (proposer c r,r,0,v,vr) \in s /\
  (vr = -1 \/ (0 <= vr /\ vr < r /\ local_q c s i vr 1 v)) /\
  all (respects_lock s i r v vr) s.

op authorizes_prevote (c : mr_config) (s : mr_history) i r v (e : mr_event) : bool =
  with e = Receive p m =>
    proposal_received i (proposer c r) r v (Receive p m) /\ can_prevote c s i r v m.`5
  with e = Publish _ => false
  with e = Enter _ _ => false
  with e = Decide _ _ _ => false
  with e = Remember _ _ _ => false
  with e = CandidateInput _ _ => false
  with e = Idle => false.

op valid_update (i : int) (e : mr_event) : (int * int) option =
  with e = Publish m =>
    if m.`1 = i /\ m.`3 = 2 /\ 0 <= m.`4 then Some (m.`4,m.`2) else None
  with e = Remember p r v => if i = p then Some (v,r) else None
  with e = Receive _ _ => None
  with e = Enter _ _ => None
  with e = Decide _ _ _ => None
  with e = CandidateInput _ _ => None
  with e = Idle => None.
(* Histories are newest first. Rebuilding the queue from the tail
   preserves submission order and advances it only on a fresh proposal. *)
op private_input_for (p : int) (e : mr_event) =
  with e = CandidateInput owner _ => owner = p
  with e = _ => false.

op skip_invalid (c : mr_config) (vs : int list) : int list =
  with vs = [] => []
  with vs = v :: rest => if valid_block c v then vs else skip_invalid c rest.

op queue_update (c : mr_config) (p : int) (queue : int list) (e : mr_event) =
  with e = CandidateInput owner v => if owner = p then queue ++ [v] else queue
  with e = Publish m =>
    if m.`1 = p /\ m.`3 = 0 /\ m.`5 = -1 then behead (skip_invalid c queue) else queue
  with e = _ => queue.

op candidate_queue (c : mr_config) (s : mr_history) (p : int) : int list =
  with s = [] => []
  with s = e :: rest => queue_update c p (candidate_queue c rest p) e.

op known_valid (s : mr_history) (p : int) : (int * int) option =
  with s = [] => None
  with s = e :: rest =>
    let known = valid_update p e in
    if known = None then known_valid rest p else known.

op valid_pair (c : mr_config) (s : mr_history) p : int * int =
  let known = known_valid s p in
  if known <> None then oget known
  else (nth c.`4 (skip_invalid c (candidate_queue c s p)) 0,-1).

op publish_ok (c : mr_config) (s : mr_history) (m : packet) =
  let (i,r,k,v,vr) = m in
  i \in c.`1 /\ 0 <= r /\
  (if i \in c.`3 then
     (k = 0 /\ i = proposer c r) \/ ((k = 1 \/ k = 2) /\ vr = -1)
   else
     at_round s i r /\ !sent s i r k /\ !has (did_decide i) s /\
     (if k = 0 then
        i = proposer c r /\ !sent s i r 1 /\ (v,vr) = valid_pair c s i /\ valid_block c v
      else if k = 1 then
        vr = -1 /\ (v = nil_value \/ has (authorizes_prevote c s i r v) s)
      else k = 2 /\ vr = -1 /\ sent s i r 1 /\
        (if v = nil_value then 2 * total_weight_mr c < 3 * mixed_weight c s i r 1
         else valid_block c v /\ heard_proposal c s i r v /\ local_q c s i r 1 v))).

op entry_ok (c : mr_config) (s : mr_history) i r =
  is_honest c i /\ !has (did_decide i) s /\ newer s i r /\
  ((at_round s i (r - 1) /\ 2 * total_weight_mr c < 3 * mixed_weight c s i (r - 1) 2) \/
   total_weight_mr c < 3 * mixed_weight c s i r (-1)).
op decide_ok (c : mr_config) (s : mr_history) i r v =
  is_honest c i /\ valid_block c v /\ !has (did_decide i) s /\
  heard_proposal c s i r v /\ local_q c s i r 2 v.
op remember_ok (c : mr_config) (s : mr_history) i r v =
  is_honest c i /\ !has (did_decide i) s /\ at_round s i r /\ sent s i r 1 /\
  valid_block c v /\ heard_proposal c s i r v /\ local_q c s i r 1 v.

op mr_allowed (c : mr_config) (s : mr_history) (e : mr_event) : bool =
  with e = Publish m => publish_ok c s m
  with e = Receive p m => is_honest c p /\ Publish m \in s
  with e = Enter p r => entry_ok c s p r
  with e = Decide p r v => decide_ok c s p r v
  with e = Remember p r v => remember_ok c s p r v
  with e = CandidateInput p _ => is_honest c p
  with e = Idle => false.

op mr_commit c s e = if mr_allowed c s e then e :: s else s.
op legal_history (c : mr_config) (s : mr_history) : bool =
  with s = [] => true
  with s = e :: t => mr_allowed c t e /\ legal_history c t.

lemma legal_commit c s e : legal_history c s => legal_history c (mr_commit c s e).
proof. by move=> hs; rewrite /mr_commit; case (mr_allowed c s e) => he //=; rewrite he hs. qed.

lemma legal_fold c past : legal_history c (foldl (mr_commit c) [] past).
proof.
have h : forall s, legal_history c s => legal_history c (foldl (mr_commit c) s past).
- elim: past => [|e t ih] //= s hs; apply ih; exact (legal_commit c s e hs).
by apply h.
qed.

(* Inversion gives the exact earlier state in which a recorded event passed
   its guards. Prefixes are compared by membership because records persist. *)
op included (t s : mr_history) = forall e, e \in t => e \in s.

lemma included_refl s : included s s.
proof. done. qed.

lemma included_cons t s a : included t s => included t (a :: s).
proof. move=> sub e he; right; exact (sub e he). qed.

lemma included_trans a b c : included a b => included b c => included a c.
proof. by move=> ab bc e /ab /bc. qed.

lemma history_rule c s e :
  legal_history c s => e \in s =>
  exists t, included t s /\ legal_history c t /\ mr_allowed c t e.
proof.
elim: s => [|a s ih] //= [ha hs] [eq|hin].
- exists s; split; first exact (included_cons s s a (included_refl s)).
  by rewrite eq ha hs.
case: (ih hs hin) => t [ht [htl he]].
exists t; split; first exact (included_cons t s a ht).
by rewrite htl he.
qed.

lemma history_pair c s a b :
  legal_history c s => a \in s => b \in s => a <> b =>
  (exists t, included t s /\ legal_history c t /\ a \in t /\ mr_allowed c t b) \/
  (exists t, included t s /\ legal_history c t /\ b \in t /\ mr_allowed c t a).
proof.
elim: s => [|e s ih] //= [he hs] [ea|ha] [eb|hb] neq.
- by move: neq; rewrite ea eb.
- right; exists s; split; first exact (included_cons s s e (included_refl s)).
  by rewrite hs hb ea he.
- left; exists s; split; first exact (included_cons s s e (included_refl s)).
  by rewrite hs ha eb he.
case: (ih hs ha hb neq) => -[t [ext h]].
- left; exists t; split => //; exact (included_cons t s e ext).
right; exists t; split => //; exact (included_cons t s e ext).
qed.

lemma public_votesP c s r k v i :
  i \in published_votes c s r k v <=>
    i \in c.`1 /\ Publish (packet_at i r k v) \in s.
proof. by rewrite /published_votes mem_oflist mem_filter andbC. qed.

lemma received_votesP c s p r k v i :
  i \in received_votes c s p r k v <=>
    i \in c.`1 /\ Receive p (packet_at i r k v) \in s.
proof. by rewrite /received_votes mem_oflist mem_filter andbC. qed.

lemma vote_was_sent c s p m :
  legal_history c s => Receive p m \in s => Publish m \in s.
proof.
move=> hs hm; case: (history_rule c s (Receive p m) hs hm) => t [sub [_ /= [_ hp]]].
exact (sub _ hp).
qed.

lemma weight_as_tally (c : mr_config) q :
  weight c.`1 (stake_at c.`2) q = tally_weight c (mem q).
proof. by rewrite /weight /tally_weight RoundSimulation.scan_weight_big. qed.

lemma total_as_tally (c : mr_config) : total c.`1 (stake_at c.`2) = total_weight_mr c.
proof. by rewrite /total /total_weight_mr /tally_weight RoundSimulation.scan_weight_big. qed.

lemma local_q_as_set c s p r k v :
  local_q c s p r k v = has_q c (received_votes c s p r k v).
proof.
rewrite /local_q /enough_weight /has_q /quorum total_as_tally weight_as_tally.
have sub : received_votes c s p r k v \subset oflist c.`1.
- apply/subsetP => i; by rewrite received_votesP mem_oflist => -[hi _].
rewrite sub /=.
have -> : tally_weight c (mem (received_votes c s p r k v)) =
    tally_weight c (fun i => Receive p (packet_at i r k v) \in s).
- rewrite /tally_weight !RoundSimulation.scan_weight_big.
  apply congr_big_seq.
  + by move=> i hi; rewrite received_votesP hi.
  by move=> i.
done.
qed.

lemma bad_list c i : (i \in static_bad c) = (i \in c.`3).
proof. by rewrite /static_bad mem_oflist. qed.

lemma config_weights c :
  well_configured c =>
  (forall i, i \in c.`1 => 0 < stake_at c.`2 i) /\
  3 * weight c.`1 (stake_at c.`2) (static_bad c) < total c.`1 (stake_at c.`2).
proof.
rewrite /well_configured weight_as_tally total_as_tally.
have -> : mem (static_bad c) = (fun i => i \in c.`3) by apply/fun_ext => i; rewrite bad_list.
move=> [_ [_ [_ [/allP pos bound]]]].
by split.
qed.

lemma quorum_widen c a b :
  well_configured c => a \subset b => b \subset oflist c.`1 =>
  has_q c a => has_q c b.
proof.
move=> cfg sub universe [_ enough].
case: (config_weights c cfg) => pos _.
have hm := weight_mono c.`1 (stake_at c.`2) a b pos sub.
have hm3 : 3 * weight c.`1 (stake_at c.`2) a <= 3 * weight c.`1 (stake_at c.`2) b
  by rewrite ler_pmul2l.
split => //; exact (ltr_le_trans _ _ _ enough hm3).
qed.

lemma local_is_public c t s p r k v :
  well_configured c => legal_history c t => included t s =>
  local_q c t p r k v => public_q c s r k v.
proof.
move=> cfg legal ext hq; rewrite local_q_as_set in hq.
apply (quorum_widen c (received_votes c t p r k v) _ cfg _ _ hq).
- apply/subsetP => i; rewrite received_votesP public_votesP => -[hi hd].
  split => //; exact (ext _ (vote_was_sent c t p (packet_at i r k v) legal hd)).
apply/subsetP => i; by rewrite public_votesP mem_oflist => -[hi _].
qed.

lemma overlap_public c s r k v t l w :
  well_configured c => public_q c s r k v => public_q c s t l w =>
  exists i, i \notin static_bad c /\
    Publish (packet_at i r k v) \in s /\ Publish (packet_at i t l w) \in s.
proof.
move=> cfg hq hq'; case: (config_weights c cfg) => pos bad_bound.
case: (honest_overlap c.`1 (stake_at c.`2) (static_bad c)
  (published_votes c s r k v) (published_votes c s t l w) pos bad_bound hq hq') =>
  i [/public_votesP [_ hp] [/public_votesP [_ hp'] hb]].
by exists i.
qed.

lemma honest_publication c s i r k v :
  i \notin static_bad c => mr_allowed c s (Publish (packet_at i r k v)) =>
  at_round s i r /\ !sent s i r k.
proof. by rewrite bad_list => hb; rewrite /packet_at /= /publish_ok /= hb /= => -[_ [_ [hr [fresh _]]]]. qed.

lemma prevote_premises c s i r v :
  i \notin static_bad c => 0 <= v => mr_allowed c s (Publish (packet_at i r 1 v)) =>
  exists vr, can_prevote c s i r v vr.
proof.
rewrite bad_list => hb hv; rewrite /packet_at /= /publish_ok /= hb /=.
case (v = nil_value) => nv /=.
- by move: hv; rewrite nv /nil_value.
move=> [_ [_ [_ [_ [_ /hasP [e [_ hs]]]]]]].
case: e hs => // p m.
by move=> [_ h]; exists m.`5.
qed.

lemma precommit_premises c s i r v :
  i \notin static_bad c => 0 <= v => mr_allowed c s (Publish (packet_at i r 2 v)) =>
  local_q c s i r 1 v.
proof.
rewrite bad_list => hb hv; rewrite /packet_at /= /publish_ok /= hb /=.
case (v = nil_value) => nv /=.
- by move: hv; rewrite nv /nil_value.
by move=> [_ [_ [_ [_ [_ [_ [_ [_ hq]]]]]]]].
qed.

lemma vote_seen s i r k v :
  Publish (packet_at i r k v) \in s => sent s i r k.
proof.
move=> hv; apply/hasP; exists (Publish (packet_at i r k v)).
by rewrite hv /= /packet_at.
qed.

lemma honest_prevote_unique c s i r v w :
  legal_history c s => i \notin static_bad c =>
  Publish (packet_at i r 1 v) \in s => Publish (packet_at i r 1 w) \in s => v = w.
proof.
move=> hs hb hv hw; case (v = w) => eq //.
have neq : Publish (packet_at i r 1 v) <> Publish (packet_at i r 1 w).
- by rewrite /packet_at /= eq.
case: (history_pair c s _ _ hs hv hw neq) => -[t [_ [_ [hp he]]]].
- case: (honest_publication c t i r 1 w hb he) => _ fresh.
  by move: fresh; rewrite (vote_seen t i r 1 v hp).
case: (honest_publication c t i r 1 v hb he) => _ fresh.
by move: fresh; rewrite (vote_seen t i r 1 w hp).
qed.

lemma public_prevotes_unique c s r v w :
  well_configured c => legal_history c s =>
  public_q c s r 1 v => public_q c s r 1 w => v = w.
proof.
move=> cfg hs qv qw.
case: (overlap_public c s r 1 v r 1 w cfg qv qw) => i [hb [hv hw]].
exact (honest_prevote_unique c s i r v w hs hb hv hw).
qed.

lemma precommit_justifies_prevote c s i r v :
  well_configured c => legal_history c s => i \notin static_bad c => 0 <= v =>
  Publish (packet_at i r 2 v) \in s => public_q c s r 1 v.
proof.
move=> cfg hs hb hv hp.
case: (history_rule c s _ hs hp) => t [ext [ht he]].
exact (local_is_public c t s i r 1 v cfg ht ext (precommit_premises c t i r v hb hv he)).
qed.

lemma vote_entered c s i r k v :
  legal_history c s => i \notin static_bad c =>
  Publish (packet_at i r k v) \in s => entered s i r.
proof.
move=> hs hb hp; case: (history_rule c s _ hs hp) => t [ext [_ he]].
case: (honest_publication c t i r k v hb he) => -[_ [ent _]] _.
case: ent => [r0|hin]; first by left.
right; exact (ext _ hin).
qed.

lemma no_future_vote c s i r t k v :
  legal_history c s => i \notin static_bad c => at_round s i r =>
  Publish (packet_at i t k v) \in s => t <= r.
proof.
move=> hs hb [hr [_ /allP all_here]] hv.
case: (vote_entered c s i t k v hs hb hv) => [->|ent] //.
by move: (all_here _ ent) => /=.
qed.

lemma lock_requires_earlier_quorum c s i r t v w :
  well_configured c => legal_history c s => i \notin static_bad c =>
  0 <= v => 0 <= w => v <> w => r < t =>
  Publish (packet_at i r 2 v) \in s => Publish (packet_at i t 1 w) \in s =>
  exists k, r <= k /\ k < t /\ public_q c s k 1 w.
proof.
move=> cfg hs hb hv hw diff rt hp hvote.
have neq : Publish (packet_at i r 2 v) <> Publish (packet_at i t 1 w).
- by rewrite /packet_at /=.
case: (history_pair c s _ _ hs hp hvote neq) => -[u [ext [hu [hold he]]]].
- case: (prevote_premises c u i t w hb hw he) => vr [_ [_ [hpast /allP locks]]].
  have lock_rule := locks _ hold.
  move: lock_rule; rewrite /packet_at /= hv /=.
  move=> l; case: (l diff) => [[vr0 hr]|/hasP [e [eh sup]]].
  + case: hpast => [vr_nil|[_ [before q]]].
    * by move: vr0; rewrite vr_nil.
    exists vr; split => //; split => //.
    exact (local_is_public c u s i vr 1 w cfg hu ext q).
  case: e eh sup => // m eh.
  move=> [mi [mk [older [before [mv mvr]]]]].
  have he' : Publish (packet_at i m.`2 2 w) \in s.
  + have -> : packet_at i m.`2 2 w = m.
    * by rewrite /packet_at -mi -mk -mv -mvr; case: (m).
    exact (ext _ eh).
  exists m.`2; split; first exact (ltrW _ _ older).
  split => //; exact (precommit_justifies_prevote c s i m.`2 w cfg hs hb hw he').
case: (honest_publication c u i r 2 v hb he) => current _.
have le := no_future_vote c u i r t 1 w hu hb current hold.
by move: rt; rewrite ltrNge le.
qed.

lemma commit_has_prevote c s r v :
  well_configured c => legal_history c s => 0 <= v =>
  public_q c s r 2 v => 0 <= r /\ public_q c s r 1 v.
proof.
move=> cfg hs hv hq.
case: (overlap_public c s r 2 v r 2 v cfg hq hq) => i [hb [hp _]].
split; last exact (precommit_justifies_prevote c s i r v cfg hs hb hv hp).
case: (history_rule c s _ hs hp) => u [_ [_ he]].
by move: he; rewrite /packet_at /= /publish_ok /= => -[_ [hr _]].
qed.

(* Induction on the round of a putative conflicting prevote quorum. The
   lock witness from an honest overlap points to a strictly earlier one. *)
lemma commit_blocks_conflicting_prevotes c s r v w :
  well_configured c => legal_history c s => 0 <= v => 0 <= w =>
  public_q c s r 2 v => forall t, r <= t => public_q c s t 1 w => v = w.
proof.
move=> cfg hs hv hw hq.
case: (commit_has_prevote c s r v cfg hs hv hq) => r0 prevotes_r.
have barrier : forall t, 0 <= t => r <= t => public_q c s t 1 w => v = w.
- elim/sintind => t t0 ih.
  rewrite ler_eqVlt => -[eq|lt] qw.
  + move: qw; rewrite -eq => qw.
    exact (public_prevotes_unique c s r v w cfg hs prevotes_r qw).
  case (v = w) => eq //.
  case: (overlap_public c s r 2 v t 1 w cfg hq qw) => i [hb [hp hp']].
  case: (lock_requires_earlier_quorum c s i r t v w cfg hs hb hv hw eq lt hp hp') =>
    k [rk [kt qk]].
  have k0 := ler_trans _ _ _ r0 rk.
  have small : 0 <= k < t by split.
  by move: eq; rewrite (ih k small rk qk).
move=> t rt; exact (barrier t (ler_trans _ _ _ r0 rt) rt).
qed.

lemma decide_certified c s p r v :
  well_configured c => legal_history c s => Decide p r v \in s =>
  0 <= v /\ public_q c s r 2 v.
proof.
move=> cfg hs hd.
case: (history_rule c s _ hs hd) => u [ext [hu /= he]].
case: he => _ [[hv _] [_ [_ q]]].
split => //; exact (local_is_public c u s p r 2 v cfg hu ext q).
qed.

lemma cross_round_agreement c s p q r t v w :
  well_configured c => legal_history c s =>
  Decide p r v \in s => Decide q t w \in s => v = w.
proof.
move=> cfg hs hd hd'.
case: (decide_certified c s p r v cfg hs hd) => v0 qv.
case: (decide_certified c s q t w cfg hs hd') => w0 qw.
case: (ler_total r t) => order.
- case: (commit_has_prevote c s t w cfg hs w0 qw) => _ prevotes.
  exact (commit_blocks_conflicting_prevotes c s r v w cfg hs v0 w0 qv t order prevotes).
case: (commit_has_prevote c s r v cfg hs v0 qv) => _ prevotes.
rewrite eq_sym; exact (commit_blocks_conflicting_prevotes c s t w v cfg hs w0 v0 qw r order prevotes).
qed.

lemma reachable_cross_round_agreement c past p q r t v w :
  well_configured c =>
  let s = foldl (mr_commit c) [] past in
  Decide p r v \in s => Decide q t w \in s => v = w.
proof. move=> cfg s; exact (cross_round_agreement c s p q r t v w cfg (legal_fold c past)). qed.

(* At a snapshot with a latest block lock, the history form is exactly the
   latest-lock test for a non-nil prevote. "latest" describes the lock
   snapshot: its round is maximal, and all locks at that round agree. *)
lemma latest_lock_test s i r v vr l w :
  0 <= v => 0 <= w => l < r => Publish (packet_at i l 2 w) \in s =>
  (forall (m : packet), Publish m \in s => m.`1 = i => m.`3 = 2 => 0 <= m.`4 =>
     m.`2 <= l /\ (m.`2 = l => m.`4 = w)) =>
  all (respects_lock s i r v vr) s <=> (v = w \/ 0 <= vr /\ l <= vr).
proof.
move=> v0 w0 lr hp latest; split.
- move=> /allP locks; case (v = w) => vw; first by left.
  right.
  move: (locks _ hp); rewrite /packet_at /= w0 /= eq_sym.
  move=> rule; case: (rule vw) => // /hasP [e [known evidence]].
  case: e known evidence => // m known /=.
  move=> [mi [mk [later [_ [mv _]]]]].
  have mv0 : 0 <= m.`4 by rewrite mv.
  case: (latest m known mi mk mv0) => top _.
  by move: later; rewrite ltrNge top.
move=> rule; apply/allP => e he.
case: e he => // m he /=.
case (m.`1 = i /\ m.`3 = 2 /\ 0 <= m.`4 /\ m.`4 <> v) =>
  [[mi [mk [mv0 conflict]]]|_] //=.
case: (latest m he mi mk mv0) => top same.
case: rule => [vw|[vr0 lvr]].
- right; apply/hasP; exists (Publish (packet_at i l 2 w)); rewrite hp /packet_at /= lr -vw /=.
  move: top; rewrite ler_eqVlt => -[eq|lt] //.
  by move: conflict; rewrite (same eq) vw.
left; split => //; exact (ler_trans _ _ _ top lvr).
qed.

lemma lock_history_stutters s i r v vr extra :
  respects_lock (extra :: s) i r v vr extra =>
  (forall old, !superseding_lock i old r v extra) =>
  all (respects_lock (extra :: s) i r v vr) (extra :: s) =
  all (respects_lock s i r v vr) s.
proof.
move=> already no_source; rewrite /= already /=.
congr; apply/fun_ext; case=> // m /=.
by rewrite (no_source m.`2).
qed.

lemma round_entry_keeps_locks s i p r v vr next :
  all (respects_lock (Enter p next :: s) i r v vr) (Enter p next :: s) =
  all (respects_lock s i r v vr) s.
proof. by apply lock_history_stutters. qed.

lemma nil_precommit_keeps_locks s i p r v vr t :
  0 <= v =>
  let extra = Publish (packet_at p t 2 nil_value) in
  all (respects_lock (extra :: s) i r v vr) (extra :: s) =
  all (respects_lock s i r v vr) s.
proof.
move=> block extra.
have nv : nil_value <> v.
- apply/negP => eq; by move: block; rewrite -eq /nil_value.
apply lock_history_stutters.
- by rewrite /extra /packet_at /nil_value /=.
move=> k; rewrite /extra /packet_at /=.
case (p = i) => //=; case (k < t) => //=; by case (t < r) => //=.
qed.
