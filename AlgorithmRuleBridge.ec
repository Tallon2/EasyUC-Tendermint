require import AllCore Int List FSet MultiRound MultiRoundSimulation SharedClock PaperInterfaces.

(* Links to Algorithm 1 of arXiv:1807.04938v3 for one height and
   weighted quorums. These are guard obligations, not a separate interpreter. *)
op reference_lock_allows (r vr newest value proposal : int) =
  proposal = value \/ (0 <= vr /\ newest <= vr /\ vr < r).

(* Algorithm 1, lines 22–33. The latest-lock premises describe a
   snapshot with a non-nil lock. For vr = -1 only matching values pass. *)
lemma prevote_projects_to_latest_lock c s p r v newest value :
  0 <= v => 0 <= value => newest < r =>
  p \notin static_bad c => Publish (packet_at p newest 2 value) \in s =>
  (forall (m : packet), Publish m \in s => m.`1 = p => m.`3 = 2 => 0 <= m.`4 =>
     m.`2 <= newest /\ (m.`2 = newest => m.`4 = value)) =>
  mr_allowed c s (Publish (packet_at p r 1 v)) =>
  exists vr,
    valid_block c v /\ Receive p (proposer c r,r,0,v,vr) \in s /\
    (vr = -1 \/ (0 <= vr /\ vr < r /\ local_q c s p vr 1 v)) /\
    reference_lock_allows r vr newest value v.
proof.
move=> v0 w0 lr honest locked latest step.
case: (prevote_premises c s p r v honest v0 step) => vr.
rewrite /can_prevote => -[valid [proposal [evidence locks]]].
case: (latest_lock_test s p r v vr newest value v0 w0 lr locked latest) => impose _.
have lock := impose locks.
exists vr; rewrite valid proposal evidence /= /reference_lock_allows.
case: lock => [same|[nonnegative lower]]; first by left.
right; rewrite nonnegative lower /=.
case: evidence => [no_evidence|[_ [past _]]] //.
by move: nonnegative; rewrite no_evidence.
qed.

(* Algorithm 1, lines 36–43. A block precommit creates the lock and
   updates the certified valid value in one core event. *)
lemma block_precommit_projects c s p r v :
  is_honest c p => v <> nil_value =>
  mr_allowed c s (Publish (packet_at p r 2 v)) =>
  valid_block c v /\ heard_proposal c s p r v /\ local_q c s p r 1 v /\
  sent s p r 1 /\ !sent s p r 2 /\
  valid_update p (Publish (packet_at p r 2 v)) = Some (v,r).
proof.
rewrite /is_honest => -[_ honest] nonnil.
have not_corrupted : (p \in c.`3) = false by move: honest; case (p \in c.`3).
rewrite /= /publish_ok /packet_at /= not_corrupted /=.
case (v = nil_value) => nil_case /=; first by move: nonnil; rewrite nil_case.
move=> [_ [_ [_ [fresh [_ [voted [valid [proposal quorum]]]]]]]].
case: valid => v0 public_rule.
by rewrite /valid_block v0 public_rule proposal quorum voted fresh.
qed.

(* Algorithm 1, lines 49–54. The one-height projection retains the
   decision event and leaves the next-height initialization external. *)
lemma decision_projects c s p r v :
  mr_allowed c s (Decide p r v) =>
  valid_block c v /\ heard_proposal c s p r v /\ local_q c s p r 2 v /\
  !has (did_decide p) s.
proof.
rewrite /= /decide_ok.
by move=> [_ [valid [fresh [proposal quorum]]]]; rewrite valid proposal quorum fresh.
qed.

(* Algorithm 1, lines 20–21. The strict proposal timer belongs to
   a nonproposer. Historical demonstration sessions retain their interface. *)
lemma configured_proposer_has_no_proposal_timer c s r :
  configured c => !live_guard c s (proposer c r,r,0).
proof. by move=> mode; rewrite /live_guard /= mode /=. qed.

(* Algorithm 1, lines 55–56. Direct higher-round catch-up requires
   more than one third of the voting weight of distinct local origins. *)
lemma selected_catchup_projects c s p r :
  first_matching (owner_command_enabled c s) (owner_commands c s p) = Some (Advance p r) =>
  newer s p r /\ total_weight_mr c < 3 * mixed_weight c s p r (-1).
proof.
move=> chosen.
case: (selected_rule_enabled _ _ _ chosen) => _.
rewrite /= /owner_command_enabled /= /entry_ok.
by move=> [weight [_ [_ [higher _]]]]; rewrite higher weight.
qed.

(* Algorithm 1, lines 57–67. A matching, due timer selects the matching
   nil prevote, nil precommit, or next-round command. *)
lemma matching_timeout_projects c s now book tag generation :
  live_guard c s tag => armed tag book => (timer_at tag book).`2 = generation =>
  (timer_at tag book).`4 <= now - (timer_at tag book).`3 =>
  (poll_timer c s now book tag generation).`1 =
    (if tag.`3 = 0 then Some (Prevote tag.`1 tag.`2 nil_value)
     else if tag.`3 = 1 then Some (Precommit tag.`1 tag.`2 nil_value)
     else Some (Advance tag.`1 (tag.`2 + 1))).
proof.
move=> live active same due.
rewrite (due_wakeup_plans_phase c s now book tag generation live active same due) /= /expiry_command.
by case (tag.`3 = 0); case (tag.`3 = 1).
qed.
