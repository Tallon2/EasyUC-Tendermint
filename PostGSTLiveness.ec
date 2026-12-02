require import AllCore Int IntDiv List StdRing StdOrder.

type time_claim = int -> bool.
type timeout_policy = (int -> int) * (int -> int) * (int -> int).

op later (claim : time_claim) =
  forall a b, a <= b => claim a => claim b.

(* A step states the service guarantee needed after its predecessor.
   The escape predicate represents progress that made that step unnecessary. *)
op service_chain (previous escape : time_claim) (steps : (int * time_claim) list) : bool =
  with steps = [] => true
  with steps = step :: rest =>
    let (delay,next) = step in
    0 <= delay /\ (forall t, previous t => escape (t+delay) \/ next (t+delay)) /\
    service_chain next escape rest.

op elapsed (steps : (int * time_claim) list) = foldr (fun (s : int * time_claim) d => s.`1 + d) 0 steps.
op final_claim (start : time_claim) (steps : (int * time_claim) list) : time_claim =
  with steps = [] => start
  with steps = step :: rest => final_claim step.`2 rest.

lemma service_chain_elapsed previous escape steps :
  service_chain previous escape steps => 0 <= elapsed steps.
proof.
elim: steps previous => [|[delay next] xs ih] //= previous.
move=> [delay0 [_ service]]; rewrite /elapsed /= -/elapsed.
by apply addz_ge0=> //; apply (ih next).
qed.

lemma service_chain_sound previous escape steps t :
  later escape => service_chain previous escape steps => previous t =>
  escape (t + elapsed steps) \/ final_claim previous steps (t + elapsed steps).
proof.
move=> mono.
elim: steps previous t => [|[delay next] xs ih] /= previous t.
- rewrite /elapsed /=; by move=> reached; right.
move=> [delay0 [service rest]] start.
rewrite /elapsed /= -/elapsed addzA.
case: (service t start) => [early|reached].
- left; apply (mono (t+delay)); last exact early.
  rewrite lez_addl; exact (service_chain_elapsed next escape xs rest).
exact (ih next (t+delay) rest reached).
qed.

op never (_ : int) = false.
op fail_cost (p : timeout_policy) d r =
  p.`3 (r-1) + p.`1 r + p.`2 r + p.`3 r + 3*d.
op success_cost (p : timeout_policy) d r = 4*d + p.`3 (r-1).

(* These are the post-GST service obligations in the manuscript's
   exact-timer and immediate-processing specialization. *)
op failed_services (p : timeout_policy) d r entered voted votes_seen precommitted commits_seen =
  [(d+p.`3 (r-1),entered);(p.`1 r,voted);(d,votes_seen);
   (p.`2 r,precommitted);(d,commits_seen);(p.`3 r,never)].

lemma failed_round_service p d r entered voted votes_seen precommitted commits_seen ready escape t :
  later escape =>
  service_chain ready escape (failed_services p d r entered voted votes_seen precommitted commits_seen) =>
  ready t => escape (t + fail_cost p d r).
proof.
move=> mono schedule ready_at.
have reached_bound := service_chain_sound ready escape _ t mono schedule ready_at.
move: reached_bound; rewrite /failed_services /elapsed /= /never.
have -> : d + p.`3 (r-1) + (p.`1 r + (d + (p.`2 r + (d + p.`3 r)))) =
          fail_cost p d r by rewrite /fail_cost; ring.
by [].
qed.

op successful_services (p : timeout_policy) d r (entered proposal voted votes_seen precommitted commits_seen decided : time_claim) =
  [(d+p.`3 (r-1),entered);(d,proposal);(0,voted);(d,votes_seen);
   (0,precommitted);(d,commits_seen);(0,decided)].

lemma successful_round_service p d r entered proposal voted votes_seen precommitted commits_seen ready decided t :
  later decided =>
  service_chain ready decided (successful_services p d r entered proposal voted votes_seen precommitted commits_seen decided) =>
  ready t => decided (t + success_cost p d r).
proof.
move=> mono schedule ready_at.
have reached_bound := service_chain_sound ready decided _ t mono schedule ready_at.
move: reached_bound; rewrite /successful_services /elapsed /=.
have -> : d + p.`3 (r-1) + (d + (d + d)) = success_cost p d r by rewrite /success_cost; ring.
by move=> [finished|finished].
qed.

lemma proposal_margin (p : timeout_policy) d r t :
  2*d + p.`3 (r-1) < p.`1 r =>
  t + d + p.`3 (r-1) + d < t + p.`1 r.
proof.
have -> : t + d + p.`3 (r-1) + d = t + (2*d + p.`3 (r-1)) by ring.
by rewrite ltz_add2l.
qed.

op failed_prefix (cost : int -> int) r length =
  foldr (fun i total => cost i + total) 0 (range r (r+length)).

lemma failed_prefix0 cost r : failed_prefix cost r 0 = 0.
proof. by rewrite /failed_prefix /= range_geq. qed.

lemma failed_prefix_next cost r n :
  0 <= n => failed_prefix cost r (n+1) = failed_prefix cost r n + cost (r+n).
proof.
move=> n0; rewrite /failed_prefix addzA rangeSr ?lez_addl // foldr_rcons.
have sum_shift : forall (xs : int list) b,
    foldr (fun i total => cost i + total) b xs =
    foldr (fun i total => cost i + total) 0 xs + b.
- elim=> [|i rest ih] b //=.
  by rewrite ih addzA.
by apply sum_shift.
qed.

lemma failed_prefix_mono cost r i j :
  (forall n, 0 <= n => 0 <= cost (r+n)) =>
  0 <= i <= j => failed_prefix cost r i <= failed_prefix cost r j.
proof.
move=> nonnegative [i0 ij].
have : forall k, 0 <= k => failed_prefix cost r i <= failed_prefix cost r (i+k).
- elim/intind => [|k hk ih]; first by rewrite addz0.
  rewrite addzA failed_prefix_next; first by apply addz_ge0.
  apply (lez_trans (failed_prefix cost r (i+k))); first exact ih.
  rewrite lez_addl; apply nonnegative; by apply addz_ge0.
move=> step.
have k0 : 0 <= j-i by rewrite subz_ge0.
have eq : i + (j-i) = j by ring.
by move: (step (j-i) k0); rewrite eq.
qed.

lemma reach_or_decide (entry : int -> time_claim) (certificate decided : time_claim)
    (cost : int -> int) d r t n :
  0 <= n => 0 <= d => later decided => entry r t =>
  (forall j, 0 <= j < n => 0 <= cost (r+j)) =>
  (forall j at_time, 0 <= j < n => entry (r+j) at_time =>
     entry (r+j+1) (at_time+cost (r+j)) \/ certificate (at_time+cost (r+j))) =>
  (forall at_time, certificate at_time => decided (at_time+d)) =>
  entry (r+n) (t+failed_prefix cost r n) \/ decided (t+failed_prefix cost r n+d).
proof.
move=> n0 d0 later_decision start.
elim/intind: n n0 => [|k k0 ih] nonnegative failed spread.
- by rewrite addz0 failed_prefix0 addz0; left.
have smaller : forall j, 0 <= j < k => 0 <= j < k+1.
- move=> j [j0 jk]; rewrite j0 ltzS /=; exact (ltzW _ _ jk).
have prev_cost : forall j, 0 <= j < k => 0 <= cost (r+j).
- move=> j in_window; exact (nonnegative j (smaller j in_window)).
have prev_fail : forall j at_time, 0 <= j < k => entry (r+j) at_time =>
    entry (r+j+1) (at_time+cost (r+j)) \/ certificate (at_time+cost (r+j)).
- move=> j at_time in_window en; exact (failed j at_time (smaller j in_window) en).
have prev := ih prev_cost prev_fail spread.
have at_k : 0 <= k < k+1 by rewrite k0 ltzS.
rewrite failed_prefix_next // !addzA.
case: prev => [entered|finished].
- case: (failed k (t+failed_prefix cost r k) at_k entered) => [next|cert].
  + by left.
  right; exact (spread _ cert).
right; apply (later_decision (t+failed_prefix cost r k+d)); last exact finished.
rewrite lez_add2r lez_addl.
exact (nonnegative k at_k).
qed.

lemma conditional_post_gst (entry : int -> time_claim) (certificate decided : time_claim)
    (p : timeout_policy) d r t horizon good :
  0 <= good <= horizon => 0 <= d =>
  (forall j, 0 <= j => 0 <= fail_cost p d (r+j)) =>
  (forall j, 0 <= j => d <= success_cost p d (r+j)) =>
  (forall i j, 0 <= i <= j => success_cost p d (r+i) <= success_cost p d (r+j)) =>
  later decided => entry r t =>
  (forall j at_time, 0 <= j < good => entry (r+j) at_time =>
    entry (r+j+1) (at_time+fail_cost p d (r+j)) \/ certificate (at_time+fail_cost p d (r+j))) =>
  (forall at_time, certificate at_time => decided (at_time+d)) =>
  (forall at_time, entry (r+good) at_time => decided (at_time+success_cost p d (r+good))) =>
  decided (t + failed_prefix (fail_cost p d) r horizon + success_cost p d (r+horizon)).
proof.
move=> [good0 goodcap] delay0 nonnegative tail_ge tail_mono mono entered failed spread successful.
have good_range : 0 <= good <= horizon by split.
have prefix := failed_prefix_mono (fail_cost p d) r good horizon nonnegative good_range.
have prior_cost : forall j, 0 <= j < good => 0 <= fail_cost p d (r+j).
- by move=> j [j0 _]; apply nonnegative.
apply (mono (t+failed_prefix (fail_cost p d) r good+success_cost p d (r+good))).
- apply IntOrder.ler_add; first by rewrite lez_add2l.
  exact (tail_mono good horizon good_range).
case: (reach_or_decide entry certificate decided (fail_cost p d) d r t good good0 delay0 mono entered
  prior_cost failed spread) => [ready|early].
- exact (successful _ ready).
apply (mono (t+failed_prefix (fail_cost p d) r good+d)); last exact early.
by rewrite lez_add2l; exact (tail_ge good good0).
qed.

op affine a b (r : int) = a + b*r.
op linear_timeouts ap bp av bv ac bc : timeout_policy = (affine ap bp,affine av bv,affine ac bc).
op failed_constant ap av ac bc d = ap+av+2*ac-bc+3*d.
op failed_slope bp bv bc = bp+bv+2*bc.

lemma affine_fail_cost ap bp av bv ac bc d r :
  fail_cost (linear_timeouts ap bp av bv ac bc) d r =
  affine (failed_constant ap av ac bc d) (failed_slope bp bv bc) r.
proof. rewrite /fail_cost /linear_timeouts /= /affine /failed_constant /failed_slope; ring. qed.

lemma affine_prefix_doubled a b r n :
  0 <= n =>
  2 * failed_prefix (affine a b) r n = 2*n*a + b*(2*n*r + n*(n-1)).
proof.
elim/intind: n => [|k k0 ih]; first by rewrite failed_prefix0.
rewrite failed_prefix_next // mulzDr ih /affine.
ring.
qed.

lemma affine_prefix_closed a b r n :
  0 <= n =>
  failed_prefix (affine a b) r n = (2*n*a + b*(2*n*r + n*(n-1))) %/ 2.
proof.
move=> n0.
by rewrite -(affine_prefix_doubled a b r n n0) mulKz.
qed.

type failure_milestones = time_claim * time_claim * time_claim * time_claim * time_claim.
type success_milestones = time_claim * time_claim * time_claim * time_claim * time_claim * time_claim.

op failure_contract p d round ready escape (m : failure_milestones) =
  service_chain ready escape (failed_services p d round m.`1 m.`2 m.`3 m.`4 m.`5).
op success_contract p d round ready decided (m : success_milestones) =
  service_chain ready decided (successful_services p d round m.`1 m.`2 m.`3 m.`4 m.`5 m.`6 decided).

lemma post_gst_from_services (entry : int -> time_claim) (certificate decided : time_claim)
    (failures : int -> failure_milestones) (success : success_milestones)
    p d gst r t horizon good :
  gst < t => 0 < r => 0 <= good <= horizon => 0 <= d =>
  (forall j, 0 <= j => 0 <= fail_cost p d (r+j)) =>
  (forall j, 0 <= j => d <= success_cost p d (r+j)) =>
  (forall i j, 0 <= i <= j => success_cost p d (r+i) <= success_cost p d (r+j)) =>
  (forall i, later (entry i)) => later certificate => later decided =>
  entry r t =>
  (forall j, 0 <= j < good =>
    failure_contract p d (r+j) (entry (r+j))
      (fun u => entry (r+j+1) u \/ certificate u) (failures j)) =>
  (forall at_time, certificate at_time => decided (at_time+d)) =>
  success_contract p d (r+good) (entry (r+good)) decided success =>
  decided (t + failed_prefix (fail_cost p d) r horizon + success_cost p d (r+horizon)).
proof.
move=> _ _ good_range d0 costs remainder monotone entries certificates decisions initial failed spread successful.
apply (conditional_post_gst entry certificate decided p d r t horizon good
  good_range d0 costs remainder monotone decisions initial _ spread _).
- move=> j u in_window entered.
  have escape_later : later (fun v => entry (r+j+1) v \/ certificate v).
  + move=> a b le [next|available].
    * left; exact (entries (r+j+1) a b le next).
    right; exact (certificates a b le available).
  exact (failed_round_service p d (r+j) _ _ _ _ _ _ _ u escape_later (failed j in_window) entered).
move=> u entered.
exact (successful_round_service p d (r+good) _ _ _ _ _ _ _ _ u decisions successful entered).
qed.

op adequate_timeouts (p : timeout_policy) d r =
  2*d + p.`3 (r-1) < p.`1 r /\ 2*d < p.`2 r /\ 2*d < p.`3 r.

lemma timer_windows (p : timeout_policy) d r entered votes_at commits_at :
  adequate_timeouts p d r =>
  entered+d+p.`3 (r-1)+d < entered+p.`1 r /\
  votes_at+2*d < votes_at+p.`2 r /\ commits_at+2*d < commits_at+p.`3 r.
proof.
move=> [propose [prevote precommit]].
by rewrite (proposal_margin p d r entered propose) !ltz_add2l prevote precommit.
qed.

lemma linear_success_cost_mono ap bp av bv ac bc d i j :
  0 <= bc => i <= j =>
  success_cost (linear_timeouts ap bp av bv ac bc) d i <=
  success_cost (linear_timeouts ap bp av bv ac bc) d j.
proof.
move=> slope ordered.
rewrite /success_cost /linear_timeouts /= /affine !lez_add2l.
apply IntOrder.ler_wpmul2l=> //.
have -> : i - 1 = i + (-1) by ring.
have -> : j - 1 = j + (-1) by ring.
by rewrite lez_add2r.
qed.

lemma linear_failed_prefix_closed ap bp av bv ac bc d r n :
  0 <= n =>
  let a = failed_constant ap av ac bc d in
  let b = failed_slope bp bv bc in
  failed_prefix (fail_cost (linear_timeouts ap bp av bv ac bc) d) r n =
    (2*n*a + b*(2*n*r + n*(n-1))) %/ 2.
proof.
move=> n0 a b.
have -> : fail_cost (linear_timeouts ap bp av bv ac bc) d = affine a b.
- apply/fun_ext=> i.
  exact (affine_fail_cost ap bp av bv ac bc d i).
exact (affine_prefix_closed a b r n n0).
qed.
