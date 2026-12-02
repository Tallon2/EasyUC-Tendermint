require import AllCore List SharedClock SharedClockDemo MultiRound MultiRoundSimulation.

(* Concrete rewrite certificates for the interpreter. Each equation follows
   from the same execution operations used in the general proof. Hints are
   enabled one command at a time to avoid exploring unrelated prefixes. *)
op route_prefix ['a]
    (step : 'a global_state -> global_command -> 'a global_state * shared_notice) n =
  foldl (fun g (x : global_command * shared_notice) => (step g x.`1).`1)
    globals_empty (take n clock_scenario).

op clock_real_prefix = route_prefix shared_real.
op clock_ideal_prefix = route_prefix shared_ideal.

lemma clock_real_01 :
  shared_real globals_empty (ClientInput (NewSession 10 (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42))) = (clock_real_prefix 1,SessionReady 10).
proof. by cbv delta. qed.

lemma clock_ideal_01 :
  shared_ideal globals_empty (ClientInput (NewSession 10 (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42))) = (clock_ideal_prefix 1,SessionReady 10).
proof. by cbv delta. qed.

lemma clock_real_02 :
  shared_real (clock_real_prefix 1) (ClientInput (NewSession 20 (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 77))) = (clock_real_prefix 2,SessionReady 20).
proof. by cbv delta. qed.

lemma clock_ideal_02 :
  shared_ideal (clock_ideal_prefix 1) (ClientInput (NewSession 20 (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 77))) = (clock_ideal_prefix 2,SessionReady 20).
proof. by cbv delta. qed.

lemma clock_real_03 :
  shared_real (clock_real_prefix 2) (ClientInput (NewSession 10 (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 99))) = (clock_real_prefix 3,Refused).
proof. by cbv delta. qed.

lemma clock_ideal_03 :
  shared_ideal (clock_ideal_prefix 2) (ClientInput (NewSession 10 (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 99))) = (clock_ideal_prefix 3,Refused).
proof. by cbv delta. qed.

lemma clock_real_04 :
  shared_real (clock_real_prefix 3) (ClientInput (ReadClock)) = (clock_real_prefix 4,TimeRead 0).
proof. by cbv delta. qed.

lemma clock_ideal_04 :
  shared_ideal (clock_ideal_prefix 3) (ClientInput (ReadClock)) = (clock_ideal_prefix 4,TimeRead 0).
proof. by cbv delta. qed.

lemma clock_real_05 :
  shared_real (clock_real_prefix 4) (SchedulerInput (InSession 10 (Drive (Prevote 0 0 (-1))))) = (clock_real_prefix 5,SessionNotice 10 (Protocol (0,0,0,0,0,0))).
proof. by cbv delta. qed.

lemma clock_ideal_05 :
  shared_ideal (clock_ideal_prefix 4) (SchedulerInput (InSession 10 (Drive (Prevote 0 0 (-1))))) = (clock_ideal_prefix 5,SessionNotice 10 (Protocol (0,0,0,0,0,0))).
proof. by cbv delta. qed.

lemma clock_output_05 : decision_output (SessionNotice 10 (Protocol (0,0,0,0,0,0))) = false.
proof. by cbv delta. qed.

lemma clock_real_06 :
  shared_real (clock_real_prefix 5) (SchedulerInput (InSession 10 (Wake (0,0,0) 0))) = (clock_real_prefix 6,SessionNotice 10 (Stale (0,0,0) 0)).
proof. by cbv delta. qed.

lemma clock_ideal_06 :
  shared_ideal (clock_ideal_prefix 5) (SchedulerInput (InSession 10 (Wake (0,0,0) 0))) = (clock_ideal_prefix 6,SessionNotice 10 (Stale (0,0,0) 0)).
proof. by cbv delta. qed.

lemma clock_output_06 : decision_output (SessionNotice 10 (Stale (0,0,0) 0)) = false.
proof. by cbv delta. qed.

lemma clock_real_07 :
  shared_real (clock_real_prefix 6) (SchedulerInput (InSession 10 (Drive (Propose 0 0)))) = (clock_real_prefix 7,SessionNotice 10 (Protocol (1,0,0,0,42,-1))).
proof. by cbv delta. qed.

lemma clock_ideal_07 :
  shared_ideal (clock_ideal_prefix 6) (SchedulerInput (InSession 10 (Drive (Propose 0 0)))) = (clock_ideal_prefix 7,SessionNotice 10 (Protocol (1,0,0,0,42,-1))).
proof. by cbv delta. qed.

lemma clock_output_07 : decision_output (SessionNotice 10 (Protocol (1,0,0,0,42,-1))) = false.
proof. by cbv delta. qed.

lemma clock_real_08 :
  shared_real (clock_real_prefix 7) (SchedulerInput (InSession 20 (DeliverFrom 10 0 (0,0,0,42,-1)))) = (clock_real_prefix 8,SessionNotice 20 (Protocol (0,0,0,0,0,0))).
proof. by cbv delta. qed.

lemma clock_ideal_08 :
  shared_ideal (clock_ideal_prefix 7) (SchedulerInput (InSession 20 (DeliverFrom 10 0 (0,0,0,42,-1)))) = (clock_ideal_prefix 8,SessionNotice 20 (Protocol (0,0,0,0,0,0))).
proof. by cbv delta. qed.

lemma clock_output_08 : decision_output (SessionNotice 20 (Protocol (0,0,0,0,0,0))) = false.
proof. by cbv delta. qed.

lemma clock_real_09 :
  shared_real (clock_real_prefix 8) (SchedulerInput (InSession 20 (DeliverFrom 20 0 (0,0,0,42,-1)))) = (clock_real_prefix 9,SessionNotice 20 (Protocol (0,0,0,0,0,0))).
proof. by cbv delta. qed.

lemma clock_ideal_09 :
  shared_ideal (clock_ideal_prefix 8) (SchedulerInput (InSession 20 (DeliverFrom 20 0 (0,0,0,42,-1)))) = (clock_ideal_prefix 9,SessionNotice 20 (Protocol (0,0,0,0,0,0))).
proof. by cbv delta. qed.

lemma clock_output_09 : decision_output (SessionNotice 20 (Protocol (0,0,0,0,0,0))) = false.
proof. by cbv delta. qed.

lemma clock_real_10 :
  shared_real (clock_real_prefix 9) (SchedulerInput (InSession 10 (Arm (0,0,0)))) = (clock_real_prefix 10,SessionNotice 10 (Armed (0,0,0) 0)).
proof. by cbv delta. qed.

lemma clock_ideal_10 :
  shared_ideal (clock_ideal_prefix 9) (SchedulerInput (InSession 10 (Arm (0,0,0)))) = (clock_ideal_prefix 10,SessionNotice 10 (Armed (0,0,0) 0)).
proof. by cbv delta. qed.

lemma clock_output_10 : decision_output (SessionNotice 10 (Armed (0,0,0) 0)) = false.
proof. by cbv delta. qed.

lemma clock_real_11 :
  shared_real (clock_real_prefix 10) (SchedulerInput (InSession 10 (Arm (0,0,0)))) = (clock_real_prefix 11,SessionNotice 10 (Protocol (0,0,0,0,0,0))).
proof. by cbv delta. qed.

lemma clock_ideal_11 :
  shared_ideal (clock_ideal_prefix 10) (SchedulerInput (InSession 10 (Arm (0,0,0)))) = (clock_ideal_prefix 11,SessionNotice 10 (Protocol (0,0,0,0,0,0))).
proof. by cbv delta. qed.

lemma clock_output_11 : decision_output (SessionNotice 10 (Protocol (0,0,0,0,0,0))) = false.
proof. by cbv delta. qed.

lemma clock_real_12 :
  shared_real (clock_real_prefix 11) (SchedulerInput (InSession 10 (Wake (0,0,0) 0))) = (clock_real_prefix 12,SessionNotice 10 (Remaining (0,0,0) 0)).
proof. by cbv delta. qed.

lemma clock_ideal_12 :
  shared_ideal (clock_ideal_prefix 11) (SchedulerInput (InSession 10 (Wake (0,0,0) 0))) = (clock_ideal_prefix 12,SessionNotice 10 (Remaining (0,0,0) 0)).
proof. by cbv delta. qed.

lemma clock_output_12 : decision_output (SessionNotice 10 (Remaining (0,0,0) 0)) = false.
proof. by cbv delta. qed.

lemma clock_real_13 :
  shared_real (clock_real_prefix 12) (ClientInput (Tick)) = (clock_real_prefix 13,TimeAdvanced 1).
proof. by cbv delta. qed.

lemma clock_ideal_13 :
  shared_ideal (clock_ideal_prefix 12) (ClientInput (Tick)) = (clock_ideal_prefix 13,TimeAdvanced 1).
proof. by cbv delta. qed.

lemma clock_real_14 :
  shared_real (clock_real_prefix 13) (SchedulerInput (ReadShared)) = (clock_real_prefix 14,TimeRead 1).
proof. by cbv delta. qed.

lemma clock_ideal_14 :
  shared_ideal (clock_ideal_prefix 13) (SchedulerInput (ReadShared)) = (clock_ideal_prefix 14,TimeRead 1).
proof. by cbv delta. qed.

lemma clock_output_14 : decision_output (TimeRead 1) = false.
proof. by cbv delta. qed.

lemma clock_real_15 :
  shared_real (clock_real_prefix 14) (SchedulerInput (InSession 20 (Arm (0,0,0)))) = (clock_real_prefix 15,SessionNotice 20 (Armed (0,0,0) 0)).
proof. by cbv delta. qed.

lemma clock_ideal_15 :
  shared_ideal (clock_ideal_prefix 14) (SchedulerInput (InSession 20 (Arm (0,0,0)))) = (clock_ideal_prefix 15,SessionNotice 20 (Armed (0,0,0) 0)).
proof. by cbv delta. qed.

lemma clock_output_15 : decision_output (SessionNotice 20 (Armed (0,0,0) 0)) = false.
proof. by cbv delta. qed.

lemma clock_real_16 :
  shared_real (clock_real_prefix 15) (SchedulerInput (InSession 10 (Wake (0,0,0) 0))) = (clock_real_prefix 16,SessionNotice 10 (Protocol (1,0,0,1,-1,-1))).
proof. by cbv delta. qed.

lemma clock_ideal_16 :
  shared_ideal (clock_ideal_prefix 15) (SchedulerInput (InSession 10 (Wake (0,0,0) 0))) = (clock_ideal_prefix 16,SessionNotice 10 (Protocol (1,0,0,1,-1,-1))).
proof. by cbv delta. qed.

lemma clock_output_16 : decision_output (SessionNotice 10 (Protocol (1,0,0,1,-1,-1))) = false.
proof. by cbv delta. qed.

lemma clock_real_17 :
  shared_real (clock_real_prefix 16) (SchedulerInput (InSession 20 (Wake (0,0,0) 0))) = (clock_real_prefix 17,SessionNotice 20 (Remaining (0,0,0) 0)).
proof. by cbv delta. qed.

lemma clock_ideal_17 :
  shared_ideal (clock_ideal_prefix 16) (SchedulerInput (InSession 20 (Wake (0,0,0) 0))) = (clock_ideal_prefix 17,SessionNotice 20 (Remaining (0,0,0) 0)).
proof. by cbv delta. qed.

lemma clock_output_17 : decision_output (SessionNotice 20 (Remaining (0,0,0) 0)) = false.
proof. by cbv delta. qed.

lemma clock_real_18 :
  shared_real (clock_real_prefix 17) (SchedulerInput (InSession 10 (Wake (0,0,0) 0))) = (clock_real_prefix 18,SessionNotice 10 (Stale (0,0,0) 0)).
proof. by cbv delta. qed.

lemma clock_ideal_18 :
  shared_ideal (clock_ideal_prefix 17) (SchedulerInput (InSession 10 (Wake (0,0,0) 0))) = (clock_ideal_prefix 18,SessionNotice 10 (Stale (0,0,0) 0)).
proof. by cbv delta. qed.

lemma clock_output_18 : decision_output (SessionNotice 10 (Stale (0,0,0) 0)) = false.
proof. by cbv delta. qed.

lemma clock_real_19 :
  shared_real (clock_real_prefix 18) (SchedulerInput (InSession 20 (Drive (Propose 0 0)))) = (clock_real_prefix 19,SessionNotice 20 (Protocol (1,0,0,0,77,-1))).
proof. by cbv delta. qed.

lemma clock_ideal_19 :
  shared_ideal (clock_ideal_prefix 18) (SchedulerInput (InSession 20 (Drive (Propose 0 0)))) = (clock_ideal_prefix 19,SessionNotice 20 (Protocol (1,0,0,0,77,-1))).
proof. by cbv delta. qed.

lemma clock_output_19 : decision_output (SessionNotice 20 (Protocol (1,0,0,0,77,-1))) = false.
proof. by cbv delta. qed.

lemma clock_real_20 :
  shared_real (clock_real_prefix 19) (SchedulerInput (InSession 20 (DeliverFrom 20 0 (0,0,0,77,-1)))) = (clock_real_prefix 20,SessionNotice 20 (Protocol (2,0,0,0,0,0))).
proof. by cbv delta. qed.

lemma clock_ideal_20 :
  shared_ideal (clock_ideal_prefix 19) (SchedulerInput (InSession 20 (DeliverFrom 20 0 (0,0,0,77,-1)))) = (clock_ideal_prefix 20,SessionNotice 20 (Protocol (2,0,0,0,0,0))).
proof. by cbv delta. qed.

lemma clock_output_20 : decision_output (SessionNotice 20 (Protocol (2,0,0,0,0,0))) = false.
proof. by cbv delta. qed.

lemma clock_real_21 :
  shared_real (clock_real_prefix 20) (SchedulerInput (InSession 20 (Drive (Prevote 0 0 77)))) = (clock_real_prefix 21,SessionNotice 20 (Protocol (1,0,0,1,77,-1))).
proof. by cbv delta. qed.

lemma clock_ideal_21 :
  shared_ideal (clock_ideal_prefix 20) (SchedulerInput (InSession 20 (Drive (Prevote 0 0 77)))) = (clock_ideal_prefix 21,SessionNotice 20 (Protocol (1,0,0,1,77,-1))).
proof. by cbv delta. qed.

lemma clock_output_21 : decision_output (SessionNotice 20 (Protocol (1,0,0,1,77,-1))) = false.
proof. by cbv delta. qed.

lemma clock_real_22 :
  shared_real (clock_real_prefix 21) (SchedulerInput (InSession 20 (Wake (0,0,0) 0))) = (clock_real_prefix 22,SessionNotice 20 (Stale (0,0,0) 0)).
proof. by cbv delta. qed.

lemma clock_ideal_22 :
  shared_ideal (clock_ideal_prefix 21) (SchedulerInput (InSession 20 (Wake (0,0,0) 0))) = (clock_ideal_prefix 22,SessionNotice 20 (Stale (0,0,0) 0)).
proof. by cbv delta. qed.

lemma clock_output_22 : decision_output (SessionNotice 20 (Stale (0,0,0) 0)) = false.
proof. by cbv delta. qed.

lemma clock_real_23 :
  shared_real (clock_real_prefix 22) (SchedulerInput (InSession 10 (DeliverFrom 10 0 (0,0,1,-1,-1)))) = (clock_real_prefix 23,SessionNotice 10 (Protocol (2,0,0,0,0,0))).
proof. by cbv delta. qed.

lemma clock_ideal_23 :
  shared_ideal (clock_ideal_prefix 22) (SchedulerInput (InSession 10 (DeliverFrom 10 0 (0,0,1,-1,-1)))) = (clock_ideal_prefix 23,SessionNotice 10 (Protocol (2,0,0,0,0,0))).
proof. by cbv delta. qed.

lemma clock_output_23 : decision_output (SessionNotice 10 (Protocol (2,0,0,0,0,0))) = false.
proof. by cbv delta. qed.

lemma clock_real_24 :
  shared_real (clock_real_prefix 23) (SchedulerInput (InSession 10 (Drive (Inject (3,0,1,99,-1))))) = (clock_real_prefix 24,SessionNotice 10 (Protocol (1,3,0,1,99,-1))).
proof. by cbv delta. qed.

lemma clock_ideal_24 :
  shared_ideal (clock_ideal_prefix 23) (SchedulerInput (InSession 10 (Drive (Inject (3,0,1,99,-1))))) = (clock_ideal_prefix 24,SessionNotice 10 (Protocol (1,3,0,1,99,-1))).
proof. by cbv delta. qed.

lemma clock_output_24 : decision_output (SessionNotice 10 (Protocol (1,3,0,1,99,-1))) = false.
proof. by cbv delta. qed.

lemma clock_real_25 :
  shared_real (clock_real_prefix 24) (SchedulerInput (InSession 10 (DeliverFrom 10 0 (3,0,1,99,-1)))) = (clock_real_prefix 25,SessionNotice 10 (Protocol (2,0,0,0,0,0))).
proof. by cbv delta. qed.

lemma clock_ideal_25 :
  shared_ideal (clock_ideal_prefix 24) (SchedulerInput (InSession 10 (DeliverFrom 10 0 (3,0,1,99,-1)))) = (clock_ideal_prefix 25,SessionNotice 10 (Protocol (2,0,0,0,0,0))).
proof. by cbv delta. qed.

lemma clock_output_25 : decision_output (SessionNotice 10 (Protocol (2,0,0,0,0,0))) = false.
proof. by cbv delta. qed.

lemma clock_real_26 :
  shared_real (clock_real_prefix 25) (SchedulerInput (InSession 10 (Drive (Precommit 0 0 (-1))))) = (clock_real_prefix 26,SessionNotice 10 (Protocol (0,0,0,0,0,0))).
proof. by cbv delta. qed.

lemma clock_ideal_26 :
  shared_ideal (clock_ideal_prefix 25) (SchedulerInput (InSession 10 (Drive (Precommit 0 0 (-1))))) = (clock_ideal_prefix 26,SessionNotice 10 (Protocol (0,0,0,0,0,0))).
proof. by cbv delta. qed.

lemma clock_output_26 : decision_output (SessionNotice 10 (Protocol (0,0,0,0,0,0))) = false.
proof. by cbv delta. qed.

lemma clock_real_27 :
  shared_real (clock_real_prefix 26) (SchedulerInput (InSession 10 (Arm (0,0,1)))) = (clock_real_prefix 27,SessionNotice 10 (Armed (0,0,1) 1)).
proof. by cbv delta. qed.

lemma clock_ideal_27 :
  shared_ideal (clock_ideal_prefix 26) (SchedulerInput (InSession 10 (Arm (0,0,1)))) = (clock_ideal_prefix 27,SessionNotice 10 (Armed (0,0,1) 1)).
proof. by cbv delta. qed.

lemma clock_output_27 : decision_output (SessionNotice 10 (Armed (0,0,1) 1)) = false.
proof. by cbv delta. qed.

lemma clock_real_28 :
  shared_real (clock_real_prefix 27) (ClientInput (Tick)) = (clock_real_prefix 28,TimeAdvanced 2).
proof. by cbv delta. qed.

lemma clock_ideal_28 :
  shared_ideal (clock_ideal_prefix 27) (ClientInput (Tick)) = (clock_ideal_prefix 28,TimeAdvanced 2).
proof. by cbv delta. qed.

lemma clock_real_29 :
  shared_real (clock_real_prefix 28) (SchedulerInput (InSession 10 (Wake (0,0,1) 1))) = (clock_real_prefix 29,SessionNotice 10 (Remaining (0,0,1) 1)).
proof. by cbv delta. qed.

lemma clock_ideal_29 :
  shared_ideal (clock_ideal_prefix 28) (SchedulerInput (InSession 10 (Wake (0,0,1) 1))) = (clock_ideal_prefix 29,SessionNotice 10 (Remaining (0,0,1) 1)).
proof. by cbv delta. qed.

lemma clock_output_29 : decision_output (SessionNotice 10 (Remaining (0,0,1) 1)) = false.
proof. by cbv delta. qed.

lemma clock_real_30 :
  shared_real (clock_real_prefix 29) (ClientInput (Tick)) = (clock_real_prefix 30,TimeAdvanced 3).
proof. by cbv delta. qed.

lemma clock_ideal_30 :
  shared_ideal (clock_ideal_prefix 29) (ClientInput (Tick)) = (clock_ideal_prefix 30,TimeAdvanced 3).
proof. by cbv delta. qed.

lemma clock_real_31 :
  shared_real (clock_real_prefix 30) (SchedulerInput (InSession 10 (Wake (0,0,1) 1))) = (clock_real_prefix 31,SessionNotice 10 (Protocol (1,0,0,2,-1,-1))).
proof. by cbv delta. qed.

lemma clock_ideal_31 :
  shared_ideal (clock_ideal_prefix 30) (SchedulerInput (InSession 10 (Wake (0,0,1) 1))) = (clock_ideal_prefix 31,SessionNotice 10 (Protocol (1,0,0,2,-1,-1))).
proof. by cbv delta. qed.

lemma clock_output_31 : decision_output (SessionNotice 10 (Protocol (1,0,0,2,-1,-1))) = false.
proof. by cbv delta. qed.

lemma clock_real_32 :
  shared_real (clock_real_prefix 31) (SchedulerInput (InSession 10 (DeliverFrom 10 0 (0,0,2,-1,-1)))) = (clock_real_prefix 32,SessionNotice 10 (Protocol (2,0,0,0,0,0))).
proof. by cbv delta. qed.

lemma clock_ideal_32 :
  shared_ideal (clock_ideal_prefix 31) (SchedulerInput (InSession 10 (DeliverFrom 10 0 (0,0,2,-1,-1)))) = (clock_ideal_prefix 32,SessionNotice 10 (Protocol (2,0,0,0,0,0))).
proof. by cbv delta. qed.

lemma clock_output_32 : decision_output (SessionNotice 10 (Protocol (2,0,0,0,0,0))) = false.
proof. by cbv delta. qed.

lemma clock_real_33 :
  shared_real (clock_real_prefix 32) (SchedulerInput (InSession 10 (Drive (Inject (3,0,2,99,-1))))) = (clock_real_prefix 33,SessionNotice 10 (Protocol (1,3,0,2,99,-1))).
proof. by cbv delta. qed.

lemma clock_ideal_33 :
  shared_ideal (clock_ideal_prefix 32) (SchedulerInput (InSession 10 (Drive (Inject (3,0,2,99,-1))))) = (clock_ideal_prefix 33,SessionNotice 10 (Protocol (1,3,0,2,99,-1))).
proof. by cbv delta. qed.

lemma clock_output_33 : decision_output (SessionNotice 10 (Protocol (1,3,0,2,99,-1))) = false.
proof. by cbv delta. qed.

lemma clock_real_34 :
  shared_real (clock_real_prefix 33) (SchedulerInput (InSession 10 (DeliverFrom 10 0 (3,0,2,99,-1)))) = (clock_real_prefix 34,SessionNotice 10 (Protocol (2,0,0,0,0,0))).
proof. by cbv delta. qed.

lemma clock_ideal_34 :
  shared_ideal (clock_ideal_prefix 33) (SchedulerInput (InSession 10 (DeliverFrom 10 0 (3,0,2,99,-1)))) = (clock_ideal_prefix 34,SessionNotice 10 (Protocol (2,0,0,0,0,0))).
proof. by cbv delta. qed.

lemma clock_output_34 : decision_output (SessionNotice 10 (Protocol (2,0,0,0,0,0))) = false.
proof. by cbv delta. qed.

lemma clock_real_35 :
  shared_real (clock_real_prefix 34) (SchedulerInput (InSession 10 (Drive (Advance 0 1)))) = (clock_real_prefix 35,SessionNotice 10 (Protocol (0,0,0,0,0,0))).
proof. by cbv delta. qed.

lemma clock_ideal_35 :
  shared_ideal (clock_ideal_prefix 34) (SchedulerInput (InSession 10 (Drive (Advance 0 1)))) = (clock_ideal_prefix 35,SessionNotice 10 (Protocol (0,0,0,0,0,0))).
proof. by cbv delta. qed.

lemma clock_output_35 : decision_output (SessionNotice 10 (Protocol (0,0,0,0,0,0))) = false.
proof. by cbv delta. qed.

lemma clock_real_36 :
  shared_real (clock_real_prefix 35) (SchedulerInput (InSession 10 (Arm (0,0,2)))) = (clock_real_prefix 36,SessionNotice 10 (Armed (0,0,2) 2)).
proof. by cbv delta. qed.

lemma clock_ideal_36 :
  shared_ideal (clock_ideal_prefix 35) (SchedulerInput (InSession 10 (Arm (0,0,2)))) = (clock_ideal_prefix 36,SessionNotice 10 (Armed (0,0,2) 2)).
proof. by cbv delta. qed.

lemma clock_output_36 : decision_output (SessionNotice 10 (Armed (0,0,2) 2)) = false.
proof. by cbv delta. qed.

lemma clock_real_37 :
  shared_real (clock_real_prefix 36) (ClientInput (Tick)) = (clock_real_prefix 37,TimeAdvanced 4).
proof. by cbv delta. qed.

lemma clock_ideal_37 :
  shared_ideal (clock_ideal_prefix 36) (ClientInput (Tick)) = (clock_ideal_prefix 37,TimeAdvanced 4).
proof. by cbv delta. qed.

lemma clock_real_38 :
  shared_real (clock_real_prefix 37) (ClientInput (Tick)) = (clock_real_prefix 38,TimeAdvanced 5).
proof. by cbv delta. qed.

lemma clock_ideal_38 :
  shared_ideal (clock_ideal_prefix 37) (ClientInput (Tick)) = (clock_ideal_prefix 38,TimeAdvanced 5).
proof. by cbv delta. qed.

lemma clock_real_39 :
  shared_real (clock_real_prefix 38) (SchedulerInput (InSession 10 (Wake (0,0,2) 2))) = (clock_real_prefix 39,SessionNotice 10 (Remaining (0,0,2) 2)).
proof. by cbv delta. qed.

lemma clock_ideal_39 :
  shared_ideal (clock_ideal_prefix 38) (SchedulerInput (InSession 10 (Wake (0,0,2) 2))) = (clock_ideal_prefix 39,SessionNotice 10 (Remaining (0,0,2) 2)).
proof. by cbv delta. qed.

lemma clock_output_39 : decision_output (SessionNotice 10 (Remaining (0,0,2) 2)) = false.
proof. by cbv delta. qed.

lemma clock_real_40 :
  shared_real (clock_real_prefix 39) (ClientInput (Tick)) = (clock_real_prefix 40,TimeAdvanced 6).
proof. by cbv delta. qed.

lemma clock_ideal_40 :
  shared_ideal (clock_ideal_prefix 39) (ClientInput (Tick)) = (clock_ideal_prefix 40,TimeAdvanced 6).
proof. by cbv delta. qed.

lemma clock_real_41 :
  shared_real (clock_real_prefix 40) (SchedulerInput (InSession 10 (Wake (0,0,2) 2))) = (clock_real_prefix 41,SessionNotice 10 (Protocol (5,0,1,0,0,0))).
proof. by cbv delta. qed.

lemma clock_ideal_41 :
  shared_ideal (clock_ideal_prefix 40) (SchedulerInput (InSession 10 (Wake (0,0,2) 2))) = (clock_ideal_prefix 41,SessionNotice 10 (Protocol (5,0,1,0,0,0))).
proof. by cbv delta. qed.

lemma clock_output_41 : decision_output (SessionNotice 10 (Protocol (5,0,1,0,0,0))) = false.
proof. by cbv delta. qed.

lemma clock_real_42 :
  shared_real (clock_real_prefix 41) (SchedulerInput (InSession 10 (Wake (0,0,2) 2))) = (clock_real_prefix 42,SessionNotice 10 (Stale (0,0,2) 2)).
proof. by cbv delta. qed.

lemma clock_ideal_42 :
  shared_ideal (clock_ideal_prefix 41) (SchedulerInput (InSession 10 (Wake (0,0,2) 2))) = (clock_ideal_prefix 42,SessionNotice 10 (Stale (0,0,2) 2)).
proof. by cbv delta. qed.

lemma clock_output_42 : decision_output (SessionNotice 10 (Stale (0,0,2) 2)) = false.
proof. by cbv delta. qed.

lemma clock_real_43 :
  shared_real (clock_real_prefix 42) (SchedulerInput (InSession 10 (Arm (0,1,0)))) = (clock_real_prefix 43,SessionNotice 10 (Armed (0,1,0) 3)).
proof. by cbv delta. qed.

lemma clock_ideal_43 :
  shared_ideal (clock_ideal_prefix 42) (SchedulerInput (InSession 10 (Arm (0,1,0)))) = (clock_ideal_prefix 43,SessionNotice 10 (Armed (0,1,0) 3)).
proof. by cbv delta. qed.

lemma clock_output_43 : decision_output (SessionNotice 10 (Armed (0,1,0) 3)) = false.
proof. by cbv delta. qed.

lemma clock_real_44 :
  shared_real (clock_real_prefix 43) (SchedulerInput (InSession 10 (Wake (0,1,0) 0))) = (clock_real_prefix 44,SessionNotice 10 (Stale (0,1,0) 0)).
proof. by cbv delta. qed.

lemma clock_ideal_44 :
  shared_ideal (clock_ideal_prefix 43) (SchedulerInput (InSession 10 (Wake (0,1,0) 0))) = (clock_ideal_prefix 44,SessionNotice 10 (Stale (0,1,0) 0)).
proof. by cbv delta. qed.

lemma clock_output_44 : decision_output (SessionNotice 10 (Stale (0,1,0) 0)) = false.
proof. by cbv delta. qed.

lemma clock_real_45 :
  shared_real (clock_real_prefix 44) (SchedulerInput (InSession 10 (Wake (0,1,0) 3))) = (clock_real_prefix 45,SessionNotice 10 (Remaining (0,1,0) 3)).
proof. by cbv delta. qed.

lemma clock_ideal_45 :
  shared_ideal (clock_ideal_prefix 44) (SchedulerInput (InSession 10 (Wake (0,1,0) 3))) = (clock_ideal_prefix 45,SessionNotice 10 (Remaining (0,1,0) 3)).
proof. by cbv delta. qed.

lemma clock_output_45 : decision_output (SessionNotice 10 (Remaining (0,1,0) 3)) = false.
proof. by cbv delta. qed.

lemma clock_real_46 :
  shared_real (clock_real_prefix 45) (SchedulerInput (InSession 20 (Drive (Inject (3,0,1,77,-1))))) = (clock_real_prefix 46,SessionNotice 20 (Protocol (1,3,0,1,77,-1))).
proof. by cbv delta. qed.

lemma clock_ideal_46 :
  shared_ideal (clock_ideal_prefix 45) (SchedulerInput (InSession 20 (Drive (Inject (3,0,1,77,-1))))) = (clock_ideal_prefix 46,SessionNotice 20 (Protocol (1,3,0,1,77,-1))).
proof. by cbv delta. qed.

lemma clock_output_46 : decision_output (SessionNotice 20 (Protocol (1,3,0,1,77,-1))) = false.
proof. by cbv delta. qed.

lemma clock_real_47 :
  shared_real (clock_real_prefix 46) (SchedulerInput (InSession 20 (DeliverFrom 20 0 (0,0,1,77,-1)))) = (clock_real_prefix 47,SessionNotice 20 (Protocol (2,0,0,0,0,0))).
proof. by cbv delta. qed.

lemma clock_ideal_47 :
  shared_ideal (clock_ideal_prefix 46) (SchedulerInput (InSession 20 (DeliverFrom 20 0 (0,0,1,77,-1)))) = (clock_ideal_prefix 47,SessionNotice 20 (Protocol (2,0,0,0,0,0))).
proof. by cbv delta. qed.

lemma clock_output_47 : decision_output (SessionNotice 20 (Protocol (2,0,0,0,0,0))) = false.
proof. by cbv delta. qed.

lemma clock_real_48 :
  shared_real (clock_real_prefix 47) (SchedulerInput (InSession 20 (DeliverFrom 20 0 (3,0,1,77,-1)))) = (clock_real_prefix 48,SessionNotice 20 (Protocol (2,0,0,0,0,0))).
proof. by cbv delta. qed.

lemma clock_ideal_48 :
  shared_ideal (clock_ideal_prefix 47) (SchedulerInput (InSession 20 (DeliverFrom 20 0 (3,0,1,77,-1)))) = (clock_ideal_prefix 48,SessionNotice 20 (Protocol (2,0,0,0,0,0))).
proof. by cbv delta. qed.

lemma clock_output_48 : decision_output (SessionNotice 20 (Protocol (2,0,0,0,0,0))) = false.
proof. by cbv delta. qed.

lemma clock_real_49 :
  shared_real (clock_real_prefix 48) (SchedulerInput (InSession 20 (Drive (Precommit 0 0 77)))) = (clock_real_prefix 49,SessionNotice 20 (Protocol (1,0,0,2,77,-1))).
proof. by cbv delta. qed.

lemma clock_ideal_49 :
  shared_ideal (clock_ideal_prefix 48) (SchedulerInput (InSession 20 (Drive (Precommit 0 0 77)))) = (clock_ideal_prefix 49,SessionNotice 20 (Protocol (1,0,0,2,77,-1))).
proof. by cbv delta. qed.

lemma clock_output_49 : decision_output (SessionNotice 20 (Protocol (1,0,0,2,77,-1))) = false.
proof. by cbv delta. qed.

lemma clock_real_50 :
  shared_real (clock_real_prefix 49) (SchedulerInput (InSession 20 (Drive (Inject (3,0,2,77,-1))))) = (clock_real_prefix 50,SessionNotice 20 (Protocol (1,3,0,2,77,-1))).
proof. by cbv delta. qed.

lemma clock_ideal_50 :
  shared_ideal (clock_ideal_prefix 49) (SchedulerInput (InSession 20 (Drive (Inject (3,0,2,77,-1))))) = (clock_ideal_prefix 50,SessionNotice 20 (Protocol (1,3,0,2,77,-1))).
proof. by cbv delta. qed.

lemma clock_output_50 : decision_output (SessionNotice 20 (Protocol (1,3,0,2,77,-1))) = false.
proof. by cbv delta. qed.

lemma clock_real_51 :
  shared_real (clock_real_prefix 50) (SchedulerInput (InSession 20 (DeliverFrom 20 0 (0,0,2,77,-1)))) = (clock_real_prefix 51,SessionNotice 20 (Protocol (2,0,0,0,0,0))).
proof. by cbv delta. qed.

lemma clock_ideal_51 :
  shared_ideal (clock_ideal_prefix 50) (SchedulerInput (InSession 20 (DeliverFrom 20 0 (0,0,2,77,-1)))) = (clock_ideal_prefix 51,SessionNotice 20 (Protocol (2,0,0,0,0,0))).
proof. by cbv delta. qed.

lemma clock_output_51 : decision_output (SessionNotice 20 (Protocol (2,0,0,0,0,0))) = false.
proof. by cbv delta. qed.

lemma clock_real_52 :
  shared_real (clock_real_prefix 51) (SchedulerInput (InSession 20 (DeliverFrom 20 0 (3,0,2,77,-1)))) = (clock_real_prefix 52,SessionNotice 20 (Protocol (2,0,0,0,0,0))).
proof. by cbv delta. qed.

lemma clock_ideal_52 :
  shared_ideal (clock_ideal_prefix 51) (SchedulerInput (InSession 20 (DeliverFrom 20 0 (3,0,2,77,-1)))) = (clock_ideal_prefix 52,SessionNotice 20 (Protocol (2,0,0,0,0,0))).
proof. by cbv delta. qed.

lemma clock_output_52 : decision_output (SessionNotice 20 (Protocol (2,0,0,0,0,0))) = false.
proof. by cbv delta. qed.

lemma clock_real_53 :
  shared_real (clock_real_prefix 52) (SchedulerInput (InSession 20 (Drive (TryDecide 0 0 77)))) = (clock_real_prefix 53,SessionNotice 20 (Protocol (3,0,0,0,77,0))).
proof. by cbv delta. qed.

lemma clock_ideal_53 :
  shared_ideal (clock_ideal_prefix 52) (SchedulerInput (InSession 20 (Drive (TryDecide 0 0 77)))) = (clock_ideal_prefix 53,SessionNotice 20 (Protocol (3,0,0,0,77,0))).
proof. by cbv delta. qed.

lemma clock_output_53 : decision_output (SessionNotice 20 (Protocol (3,0,0,0,77,0))) = true.
proof. by cbv delta. qed.

lemma clock_real_54 :
  shared_real (clock_real_prefix 53) (ClientInput (ReadClock)) = (clock_real_prefix 54,TimeRead 6).
proof. by cbv delta. qed.

lemma clock_ideal_54 :
  shared_ideal (clock_ideal_prefix 53) (ClientInput (ReadClock)) = (clock_ideal_prefix 54,TimeRead 6).
proof. by cbv delta. qed.

hint rewrite clock_route_01 : clock_real_01 clock_ideal_01.
hint rewrite clock_route_02 : clock_real_02 clock_ideal_02.
hint rewrite clock_route_03 : clock_real_03 clock_ideal_03.
hint rewrite clock_route_04 : clock_real_04 clock_ideal_04.
hint rewrite clock_route_05 : clock_real_05 clock_ideal_05 clock_output_05.
hint rewrite clock_route_06 : clock_real_06 clock_ideal_06 clock_output_06.
hint rewrite clock_route_07 : clock_real_07 clock_ideal_07 clock_output_07.
hint rewrite clock_route_08 : clock_real_08 clock_ideal_08 clock_output_08.
hint rewrite clock_route_09 : clock_real_09 clock_ideal_09 clock_output_09.
hint rewrite clock_route_10 : clock_real_10 clock_ideal_10 clock_output_10.
hint rewrite clock_route_11 : clock_real_11 clock_ideal_11 clock_output_11.
hint rewrite clock_route_12 : clock_real_12 clock_ideal_12 clock_output_12.
hint rewrite clock_route_13 : clock_real_13 clock_ideal_13.
hint rewrite clock_route_14 : clock_real_14 clock_ideal_14 clock_output_14.
hint rewrite clock_route_15 : clock_real_15 clock_ideal_15 clock_output_15.
hint rewrite clock_route_16 : clock_real_16 clock_ideal_16 clock_output_16.
hint rewrite clock_route_17 : clock_real_17 clock_ideal_17 clock_output_17.
hint rewrite clock_route_18 : clock_real_18 clock_ideal_18 clock_output_18.
hint rewrite clock_route_19 : clock_real_19 clock_ideal_19 clock_output_19.
hint rewrite clock_route_20 : clock_real_20 clock_ideal_20 clock_output_20.
hint rewrite clock_route_21 : clock_real_21 clock_ideal_21 clock_output_21.
hint rewrite clock_route_22 : clock_real_22 clock_ideal_22 clock_output_22.
hint rewrite clock_route_23 : clock_real_23 clock_ideal_23 clock_output_23.
hint rewrite clock_route_24 : clock_real_24 clock_ideal_24 clock_output_24.
hint rewrite clock_route_25 : clock_real_25 clock_ideal_25 clock_output_25.
hint rewrite clock_route_26 : clock_real_26 clock_ideal_26 clock_output_26.
hint rewrite clock_route_27 : clock_real_27 clock_ideal_27 clock_output_27.
hint rewrite clock_route_28 : clock_real_28 clock_ideal_28.
hint rewrite clock_route_29 : clock_real_29 clock_ideal_29 clock_output_29.
hint rewrite clock_route_30 : clock_real_30 clock_ideal_30.
hint rewrite clock_route_31 : clock_real_31 clock_ideal_31 clock_output_31.
hint rewrite clock_route_32 : clock_real_32 clock_ideal_32 clock_output_32.
hint rewrite clock_route_33 : clock_real_33 clock_ideal_33 clock_output_33.
hint rewrite clock_route_34 : clock_real_34 clock_ideal_34 clock_output_34.
hint rewrite clock_route_35 : clock_real_35 clock_ideal_35 clock_output_35.
hint rewrite clock_route_36 : clock_real_36 clock_ideal_36 clock_output_36.
hint rewrite clock_route_37 : clock_real_37 clock_ideal_37.
hint rewrite clock_route_38 : clock_real_38 clock_ideal_38.
hint rewrite clock_route_39 : clock_real_39 clock_ideal_39 clock_output_39.
hint rewrite clock_route_40 : clock_real_40 clock_ideal_40.
hint rewrite clock_route_41 : clock_real_41 clock_ideal_41 clock_output_41.
hint rewrite clock_route_42 : clock_real_42 clock_ideal_42 clock_output_42.
hint rewrite clock_route_43 : clock_real_43 clock_ideal_43 clock_output_43.
hint rewrite clock_route_44 : clock_real_44 clock_ideal_44 clock_output_44.
hint rewrite clock_route_45 : clock_real_45 clock_ideal_45 clock_output_45.
hint rewrite clock_route_46 : clock_real_46 clock_ideal_46 clock_output_46.
hint rewrite clock_route_47 : clock_real_47 clock_ideal_47 clock_output_47.
hint rewrite clock_route_48 : clock_real_48 clock_ideal_48 clock_output_48.
hint rewrite clock_route_49 : clock_real_49 clock_ideal_49 clock_output_49.
hint rewrite clock_route_50 : clock_real_50 clock_ideal_50 clock_output_50.
hint rewrite clock_route_51 : clock_real_51 clock_ideal_51 clock_output_51.
hint rewrite clock_route_52 : clock_real_52 clock_ideal_52 clock_output_52.
hint rewrite clock_route_53 : clock_real_53 clock_ideal_53 clock_output_53.
hint rewrite clock_route_54 : clock_real_54 clock_ideal_54.
