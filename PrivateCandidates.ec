require import AllCore Int List Distr MultiRound MultiRoundSimulation SharedClock AddressedGExec ContextGExec.

(* The ideal side holds the private application inputs. They are never
   written to the authenticated channel before a proposal is published. *)
lemma input_preserves_publications s p v :
  filter is_publication (CandidateInput p v :: s) = filter is_publication s.
proof. done. qed.

lemma input_appends_to_owner c s p v :
  candidate_queue c (CandidateInput p v :: s) p = candidate_queue c s p ++ [v].
proof. done. qed.

lemma input_leaves_other_owner c s p q v :
  p <> q => candidate_queue c (CandidateInput p v :: s) q = candidate_queue c s q.
proof. by move=> other; rewrite /= other. qed.

lemma input_advances_index s p v :
  count (private_input_for p) (CandidateInput p v :: s) =
  1 + count (private_input_for p) s.
proof. done. qed.

lemma fresh_proposal_takes_first_valid c s p r :
  known_valid s p = None =>
  command_event c s (Propose p r) =
  if is_honest c p then
    Publish (p,r,0,nth c.`4 (skip_invalid c (candidate_queue c s p)) 0,-1)
  else Idle.
proof. by move=> fresh; rewrite /= /valid_pair fresh. qed.

lemma fresh_proposal_consumes_candidate c s p r v :
  candidate_queue c (Publish (p,r,0,v,-1) :: s) p =
  behead (skip_invalid c (candidate_queue c s p)).
proof. done. qed.

lemma certified_proposal_uses_public_value c s p r v vr :
  known_valid s p = Some (v,vr) => is_honest c p =>
  command_event c s (Propose p r) = Publish (p,r,0,v,vr).
proof. by move=> evidence honest; rewrite /= honest /valid_pair evidence. qed.

lemma certified_proposal_leaves_candidates c s p r v vr :
  vr <> -1 =>
  candidate_queue c (Publish (p,r,0,v,vr) :: s) p = candidate_queue c s p.
proof. by move=> certified; rewrite /= certified. qed.

lemma wrong_input_height_refused (s : mr_history addressed_state) sid h p v :
  !correct_input_height s.`2 (SubmitAt sid h p v) =>
  addressed_ideal s (Environment (SubmitAt sid h p v)) = (s,Denied).
proof.
rewrite /addressed_ideal /addressed_step /=.
case (open_height_matches s.`2 sid h) => //= _.
by case: s.
qed.

lemma ideal_submission_receipt (s : mr_history addressed_state) sid h p v session :
  correct_input_height s.`2 (SubmitAt sid h p v) =>
  s.`1.`2 sid = Some session => is_honest session.`1 p => !configured session.`1 =>
  addressed_ideal s (Environment (SubmitAt sid h p v)) =
  (((s.`1.`1,replace_session s.`1.`2 sid
       (session.`1,CandidateInput p v :: session.`2,session.`3)),s.`2),
    Wrapped (CandidateReceipt sid h p (count (private_input_for p) session.`2))).
proof.
move=> height lookup owner legacy; move: height; rewrite /= => height.
by rewrite /addressed_ideal /addressed_step /= height /= /shared_ideal /= lookup /= owner legacy.
qed.

(* This compares different input values inside either world. The session,
   owner and input index are the only public data on an accepted submission. *)
lemma receipt_hides_value s sid h p v w :
  (addressed_ideal s (Environment (SubmitAt sid h p v))).`2 =
  (addressed_ideal s (Environment (SubmitAt sid h p w))).`2.
proof.
rewrite /addressed_ideal /addressed_step /=.
case (open_height_matches s.`2 sid h) => //=.
move=> _; rewrite /shared_ideal /=; case (s.`1.`2 sid) => //= info; by case (is_honest info.`1 p /\ configured info.`1 = false).
qed.

lemma real_receipt_hides_value (s : mr_history addressed_state) sid h p v w :
  legal_sessions s.`1 =>
  (addressed_real (lift_addressed s) (Environment (SubmitAt sid h p v))).`2 =
  (addressed_real (lift_addressed s) (Environment (SubmitAt sid h p w))).`2.
proof.
move=> legal.
case: (addressed_step_pair s (Environment (SubmitAt sid h p v)) legal) => e1 _.
case: (addressed_step_pair s (Environment (SubmitAt sid h p w)) legal) => e2 _.
rewrite e1 e2; exact (receipt_hides_value s sid h p v w).
qed.

lemma on_accept_receipt_is_to_scheduler ['w 'z 'a 'x 'm] (wire : 'w addressed_state -> address_input -> 'w addressed_state * address_notice)
    (s : ('w,'z,'a,'x,'m) context_state) sid h p v k :
  (wire s.`1 (Environment (SubmitAt sid h p v))).`2 = Wrapped (CandidateReceipt sid h p k) =>
  (run_env wire s (EnvWire (SubmitAt sid h p v))).`3 =
  (AdvActor,WireReply (Wrapped (CandidateReceipt sid h p k))).
proof. by move=> receipt; rewrite /= receipt. qed.

(* The Stage 5 theorem now quantifies over programs that can submit fresh
   private inputs, because SubmitAt is a constructor of the env wire port. *)
lemma private_input_gexec ['t 'm 'z 'a 'x] (coins : 't distr)
    (initialize : 't -> 'z * 'a * (int -> 'x))
    (z : ('m,'z) env_reaction) (a : ('m,'a) adv_reaction) (x : ('m,'x) aux_reaction) budget :
  0 <= budget =>
  real_context_gexec coins initialize z a x budget =
  ideal_context_gexec coins initialize z a x budget.
proof. exact (context_gexec_distribution coins initialize z a x budget). qed.
