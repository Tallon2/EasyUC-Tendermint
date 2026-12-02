require import AllCore List MultiRound MultiRoundSimulation MultiRoundDemo.

(* These equations normalize the concrete demo inside the interpreter.
   Each result is proved by evaluating the production transition. Keeping
   histories as named prefixes prevents expansion between driver steps. *)
op route_history n =
  foldl (fun s (a : multi_command * multi_notice) => mr_commit demo_config s (command_event demo_config s a.`1))
    [] (take n commands).
op route_real_state n =
  (route_history n, filter is_publication (route_history n)).

lemma route_start : well_configured (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) = true.
proof. by cbv delta. qed.

lemma route_ready : multi_ready = (4,0,0,0,0,0).
proof. done. qed.

lemma route_command cmd : relay_command cmd = cmd.
proof. done. qed.

lemma route_notice n : relay_notice n = n.
proof. done. qed.

lemma route_real_01 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) multi_initial (Propose 0 0) = (route_real_state 1,(1,0,0,0,42,-1)).
proof. by cbv delta. qed.

lemma route_ideal_01 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) [] (Propose 0 0) = (route_history 1,(1,0,0,0,42,-1)).
proof. by cbv delta. qed.

lemma route_real_02 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 1) (Deliver 0 (0,0,0,42,-1)) = (route_real_state 2,(2,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_ideal_02 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 1) (Deliver 0 (0,0,0,42,-1)) = (route_history 2,(2,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_real_03 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 2) (Deliver 1 (0,0,0,42,-1)) = (route_real_state 3,(2,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_ideal_03 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 2) (Deliver 1 (0,0,0,42,-1)) = (route_history 3,(2,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_real_04 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 3) (Prevote 0 0 42) = (route_real_state 4,(1,0,0,1,42,-1)).
proof. by cbv delta. qed.

lemma route_ideal_04 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 3) (Prevote 0 0 42) = (route_history 4,(1,0,0,1,42,-1)).
proof. by cbv delta. qed.

lemma route_real_05 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 4) (Inject (3,0,1,42,-1)) = (route_real_state 5,(1,3,0,1,42,-1)).
proof. by cbv delta. qed.

lemma route_ideal_05 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 4) (Inject (3,0,1,42,-1)) = (route_history 5,(1,3,0,1,42,-1)).
proof. by cbv delta. qed.

lemma route_real_06 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 5) (Deliver 0 (0,0,1,42,-1)) = (route_real_state 6,(2,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_ideal_06 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 5) (Deliver 0 (0,0,1,42,-1)) = (route_history 6,(2,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_real_07 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 6) (Deliver 0 (3,0,1,42,-1)) = (route_real_state 7,(2,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_ideal_07 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 6) (Deliver 0 (3,0,1,42,-1)) = (route_history 7,(2,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_real_08 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 7) (ObservePoLC 0 0 42) = (route_real_state 8,(6,0,0,0,42,0)).
proof. by cbv delta. qed.

lemma route_ideal_08 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 7) (ObservePoLC 0 0 42) = (route_history 8,(6,0,0,0,42,0)).
proof. by cbv delta. qed.

lemma route_real_09 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 8) (Precommit 0 0 42) = (route_real_state 9,(1,0,0,2,42,-1)).
proof. by cbv delta. qed.

lemma route_ideal_09 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 8) (Precommit 0 0 42) = (route_history 9,(1,0,0,2,42,-1)).
proof. by cbv delta. qed.

lemma route_real_10 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 9) (Inject (3,0,2,42,-1)) = (route_real_state 10,(1,3,0,2,42,-1)).
proof. by cbv delta. qed.

lemma route_ideal_10 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 9) (Inject (3,0,2,42,-1)) = (route_history 10,(1,3,0,2,42,-1)).
proof. by cbv delta. qed.

lemma route_real_11 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 10) (Deliver 0 (0,0,2,42,-1)) = (route_real_state 11,(2,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_ideal_11 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 10) (Deliver 0 (0,0,2,42,-1)) = (route_history 11,(2,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_real_12 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 11) (Deliver 0 (3,0,2,42,-1)) = (route_real_state 12,(2,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_ideal_12 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 11) (Deliver 0 (3,0,2,42,-1)) = (route_history 12,(2,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_real_13 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 12) (Advance 0 1) = (route_real_state 13,(5,0,1,0,0,0)).
proof. by cbv delta. qed.

lemma route_ideal_13 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 12) (Advance 0 1) = (route_history 13,(5,0,1,0,0,0)).
proof. by cbv delta. qed.

lemma route_real_14 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 13) (Inject (3,1,0,99,-1)) = (route_real_state 14,(1,3,1,0,99,-1)).
proof. by cbv delta. qed.

lemma route_ideal_14 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 13) (Inject (3,1,0,99,-1)) = (route_history 14,(1,3,1,0,99,-1)).
proof. by cbv delta. qed.

lemma route_real_15 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 14) (Deliver 0 (3,1,0,99,-1)) = (route_real_state 15,(2,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_ideal_15 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 14) (Deliver 0 (3,1,0,99,-1)) = (route_history 15,(2,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_real_16 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 15) (Prevote 0 1 99) = (route_real_state 16,(0,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_ideal_16 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 15) (Prevote 0 1 99) = (route_history 16,(0,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_real_17 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 16) (Inject (3,1,0,99,0)) = (route_real_state 17,(1,3,1,0,99,0)).
proof. by cbv delta. qed.

lemma route_ideal_17 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 16) (Inject (3,1,0,99,0)) = (route_history 17,(1,3,1,0,99,0)).
proof. by cbv delta. qed.

lemma route_real_18 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 17) (Deliver 0 (3,1,0,99,0)) = (route_real_state 18,(2,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_ideal_18 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 17) (Deliver 0 (3,1,0,99,0)) = (route_history 18,(2,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_real_19 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 18) (Prevote 0 1 99) = (route_real_state 19,(0,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_ideal_19 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 18) (Prevote 0 1 99) = (route_history 19,(0,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_real_20 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 19) (Prevote 0 1 (-1)) = (route_real_state 20,(1,0,1,1,-1,-1)).
proof. by cbv delta. qed.

lemma route_ideal_20 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 19) (Prevote 0 1 (-1)) = (route_history 20,(1,0,1,1,-1,-1)).
proof. by cbv delta. qed.

lemma route_real_21 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 20) (Deliver 1 (0,1,1,-1,-1)) = (route_real_state 21,(2,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_ideal_21 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 20) (Deliver 1 (0,1,1,-1,-1)) = (route_history 21,(2,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_real_22 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 21) (Advance 1 1) = (route_real_state 22,(5,1,1,0,0,0)).
proof. by cbv delta. qed.

lemma route_ideal_22 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 21) (Advance 1 1) = (route_history 22,(5,1,1,0,0,0)).
proof. by cbv delta. qed.

lemma route_real_23 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 22) (Inject (3,1,0,42,0)) = (route_real_state 23,(1,3,1,0,42,0)).
proof. by cbv delta. qed.

lemma route_ideal_23 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 22) (Inject (3,1,0,42,0)) = (route_history 23,(1,3,1,0,42,0)).
proof. by cbv delta. qed.

lemma route_real_24 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 23) (Deliver 1 (3,1,0,42,0)) = (route_real_state 24,(2,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_ideal_24 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 23) (Deliver 1 (3,1,0,42,0)) = (route_history 24,(2,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_real_25 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 24) (Prevote 1 1 42) = (route_real_state 25,(0,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_ideal_25 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 24) (Prevote 1 1 42) = (route_history 25,(0,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_real_26 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 25) (Deliver 1 (0,0,1,42,-1)) = (route_real_state 26,(2,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_ideal_26 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 25) (Deliver 1 (0,0,1,42,-1)) = (route_history 26,(2,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_real_27 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 26) (Deliver 1 (3,0,1,42,-1)) = (route_real_state 27,(2,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_ideal_27 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 26) (Deliver 1 (3,0,1,42,-1)) = (route_history 27,(2,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_real_28 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 27) (Prevote 1 1 42) = (route_real_state 28,(1,1,1,1,42,-1)).
proof. by cbv delta. qed.

lemma route_ideal_28 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 27) (Prevote 1 1 42) = (route_history 28,(1,1,1,1,42,-1)).
proof. by cbv delta. qed.

lemma route_real_29 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 28) (Inject (3,1,1,99,-1)) = (route_real_state 29,(1,3,1,1,99,-1)).
proof. by cbv delta. qed.

lemma route_ideal_29 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 28) (Inject (3,1,1,99,-1)) = (route_history 29,(1,3,1,1,99,-1)).
proof. by cbv delta. qed.

lemma route_real_30 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 29) (Deliver 0 (0,1,1,-1,-1)) = (route_real_state 30,(2,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_ideal_30 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 29) (Deliver 0 (0,1,1,-1,-1)) = (route_history 30,(2,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_real_31 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 30) (Deliver 0 (3,1,1,99,-1)) = (route_real_state 31,(2,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_ideal_31 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 30) (Deliver 0 (3,1,1,99,-1)) = (route_history 31,(2,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_real_32 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 31) (Precommit 0 1 (-1)) = (route_real_state 32,(1,0,1,2,-1,-1)).
proof. by cbv delta. qed.

lemma route_ideal_32 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 31) (Precommit 0 1 (-1)) = (route_history 32,(1,0,1,2,-1,-1)).
proof. by cbv delta. qed.

lemma route_real_33 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 32) (Inject (3,1,2,99,-1)) = (route_real_state 33,(1,3,1,2,99,-1)).
proof. by cbv delta. qed.

lemma route_ideal_33 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 32) (Inject (3,1,2,99,-1)) = (route_history 33,(1,3,1,2,99,-1)).
proof. by cbv delta. qed.

lemma route_real_34 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 33) (Deliver 0 (0,1,2,-1,-1)) = (route_real_state 34,(2,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_ideal_34 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 33) (Deliver 0 (0,1,2,-1,-1)) = (route_history 34,(2,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_real_35 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 34) (Deliver 0 (3,1,2,99,-1)) = (route_real_state 35,(2,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_ideal_35 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 34) (Deliver 0 (3,1,2,99,-1)) = (route_history 35,(2,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_real_36 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 35) (Advance 0 2) = (route_real_state 36,(5,0,2,0,0,0)).
proof. by cbv delta. qed.

lemma route_ideal_36 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 35) (Advance 0 2) = (route_history 36,(5,0,2,0,0,0)).
proof. by cbv delta. qed.

lemma route_real_37 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 36) (TryDecide 0 0 42) = (route_real_state 37,(3,0,0,0,42,0)).
proof. by cbv delta. qed.

lemma route_ideal_37 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 36) (TryDecide 0 0 42) = (route_history 37,(3,0,0,0,42,0)).
proof. by cbv delta. qed.

lemma route_real_38 :
  multi_real_next (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_real_state 37) (TryDecide 0 0 42) = (route_real_state 38,(0,0,0,0,0,0)).
proof. by cbv delta. qed.

lemma route_ideal_38 :
  multi_ideal_step (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42) (route_history 37) (TryDecide 0 0 42) = (route_history 38,(0,0,0,0,0,0)).
proof. by cbv delta. qed.

hint rewrite route_base : route_start route_ready route_command route_notice.
hint rewrite route_01 : route_real_01 route_ideal_01.
hint rewrite route_02 : route_real_02 route_ideal_02.
hint rewrite route_03 : route_real_03 route_ideal_03.
hint rewrite route_04 : route_real_04 route_ideal_04.
hint rewrite route_05 : route_real_05 route_ideal_05.
hint rewrite route_06 : route_real_06 route_ideal_06.
hint rewrite route_07 : route_real_07 route_ideal_07.
hint rewrite route_08 : route_real_08 route_ideal_08.
hint rewrite route_09 : route_real_09 route_ideal_09.
hint rewrite route_10 : route_real_10 route_ideal_10.
hint rewrite route_11 : route_real_11 route_ideal_11.
hint rewrite route_12 : route_real_12 route_ideal_12.
hint rewrite route_13 : route_real_13 route_ideal_13.
hint rewrite route_14 : route_real_14 route_ideal_14.
hint rewrite route_15 : route_real_15 route_ideal_15.
hint rewrite route_16 : route_real_16 route_ideal_16.
hint rewrite route_17 : route_real_17 route_ideal_17.
hint rewrite route_18 : route_real_18 route_ideal_18.
hint rewrite route_19 : route_real_19 route_ideal_19.
hint rewrite route_20 : route_real_20 route_ideal_20.
hint rewrite route_21 : route_real_21 route_ideal_21.
hint rewrite route_22 : route_real_22 route_ideal_22.
hint rewrite route_23 : route_real_23 route_ideal_23.
hint rewrite route_24 : route_real_24 route_ideal_24.
hint rewrite route_25 : route_real_25 route_ideal_25.
hint rewrite route_26 : route_real_26 route_ideal_26.
hint rewrite route_27 : route_real_27 route_ideal_27.
hint rewrite route_28 : route_real_28 route_ideal_28.
hint rewrite route_29 : route_real_29 route_ideal_29.
hint rewrite route_30 : route_real_30 route_ideal_30.
hint rewrite route_31 : route_real_31 route_ideal_31.
hint rewrite route_32 : route_real_32 route_ideal_32.
hint rewrite route_33 : route_real_33 route_ideal_33.
hint rewrite route_34 : route_real_34 route_ideal_34.
hint rewrite route_35 : route_real_35 route_ideal_35.
hint rewrite route_36 : route_real_36 route_ideal_36.
hint rewrite route_37 : route_real_37 route_ideal_37.
hint rewrite route_38 : route_real_38 route_ideal_38.
