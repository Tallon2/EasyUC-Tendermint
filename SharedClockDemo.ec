require import AllCore List SharedClock MultiRound MultiRoundSimulation.

(* Equal start tags in two sessions, all three timeout phases, and a decision
   in one session while the other session has advanced to a different round. *)
op clock_scenario : (global_command * shared_notice) list = [
  (ClientInput (NewSession 10 (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42)), SessionReady 10);
  (ClientInput (NewSession 20 (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 77)), SessionReady 20);
  (ClientInput (NewSession 10 (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 99)), Refused);
  (ClientInput (ReadClock), TimeRead 0);
  (SchedulerInput (InSession 10 (Drive (Prevote 0 0 (-1)))), SessionNotice 10 (Protocol (0,0,0,0,0,0)));
  (SchedulerInput (InSession 10 (Wake (0,0,0) 0)), SessionNotice 10 (Stale (0,0,0) 0));
  (SchedulerInput (InSession 10 (Drive (Propose 0 0))), SessionNotice 10 (Protocol (1,0,0,0,42,-1)));
  (SchedulerInput (InSession 20 (DeliverFrom 10 0 (0,0,0,42,-1))), SessionNotice 20 (Protocol (0,0,0,0,0,0)));
  (SchedulerInput (InSession 20 (DeliverFrom 20 0 (0,0,0,42,-1))), SessionNotice 20 (Protocol (0,0,0,0,0,0)));
  (SchedulerInput (InSession 10 (Arm (0,0,0))), SessionNotice 10 (Armed (0,0,0) 0));
  (SchedulerInput (InSession 10 (Arm (0,0,0))), SessionNotice 10 (Protocol (0,0,0,0,0,0)));
  (SchedulerInput (InSession 10 (Wake (0,0,0) 0)), SessionNotice 10 (Remaining (0,0,0) 0));
  (ClientInput (Tick), TimeAdvanced 1);
  (SchedulerInput (ReadShared), TimeRead 1);
  (SchedulerInput (InSession 20 (Arm (0,0,0))), SessionNotice 20 (Armed (0,0,0) 0));
  (SchedulerInput (InSession 10 (Wake (0,0,0) 0)), SessionNotice 10 (Protocol (1,0,0,1,-1,-1)));
  (SchedulerInput (InSession 20 (Wake (0,0,0) 0)), SessionNotice 20 (Remaining (0,0,0) 0));
  (SchedulerInput (InSession 10 (Wake (0,0,0) 0)), SessionNotice 10 (Stale (0,0,0) 0));
  (SchedulerInput (InSession 20 (Drive (Propose 0 0))), SessionNotice 20 (Protocol (1,0,0,0,77,-1)));
  (SchedulerInput (InSession 20 (DeliverFrom 20 0 (0,0,0,77,-1))), SessionNotice 20 (Protocol (2,0,0,0,0,0)));
  (SchedulerInput (InSession 20 (Drive (Prevote 0 0 77))), SessionNotice 20 (Protocol (1,0,0,1,77,-1)));
  (SchedulerInput (InSession 20 (Wake (0,0,0) 0)), SessionNotice 20 (Stale (0,0,0) 0));
  (SchedulerInput (InSession 10 (DeliverFrom 10 0 (0,0,1,-1,-1))), SessionNotice 10 (Protocol (2,0,0,0,0,0)));
  (SchedulerInput (InSession 10 (Drive (Inject (3,0,1,99,-1)))), SessionNotice 10 (Protocol (1,3,0,1,99,-1)));
  (SchedulerInput (InSession 10 (DeliverFrom 10 0 (3,0,1,99,-1))), SessionNotice 10 (Protocol (2,0,0,0,0,0)));
  (SchedulerInput (InSession 10 (Drive (Precommit 0 0 (-1)))), SessionNotice 10 (Protocol (0,0,0,0,0,0)));
  (SchedulerInput (InSession 10 (Arm (0,0,1))), SessionNotice 10 (Armed (0,0,1) 1));
  (ClientInput (Tick), TimeAdvanced 2);
  (SchedulerInput (InSession 10 (Wake (0,0,1) 1)), SessionNotice 10 (Remaining (0,0,1) 1));
  (ClientInput (Tick), TimeAdvanced 3);
  (SchedulerInput (InSession 10 (Wake (0,0,1) 1)), SessionNotice 10 (Protocol (1,0,0,2,-1,-1)));
  (SchedulerInput (InSession 10 (DeliverFrom 10 0 (0,0,2,-1,-1))), SessionNotice 10 (Protocol (2,0,0,0,0,0)));
  (SchedulerInput (InSession 10 (Drive (Inject (3,0,2,99,-1)))), SessionNotice 10 (Protocol (1,3,0,2,99,-1)));
  (SchedulerInput (InSession 10 (DeliverFrom 10 0 (3,0,2,99,-1))), SessionNotice 10 (Protocol (2,0,0,0,0,0)));
  (SchedulerInput (InSession 10 (Drive (Advance 0 1))), SessionNotice 10 (Protocol (0,0,0,0,0,0)));
  (SchedulerInput (InSession 10 (Arm (0,0,2))), SessionNotice 10 (Armed (0,0,2) 2));
  (ClientInput (Tick), TimeAdvanced 4);
  (ClientInput (Tick), TimeAdvanced 5);
  (SchedulerInput (InSession 10 (Wake (0,0,2) 2)), SessionNotice 10 (Remaining (0,0,2) 2));
  (ClientInput (Tick), TimeAdvanced 6);
  (SchedulerInput (InSession 10 (Wake (0,0,2) 2)), SessionNotice 10 (Protocol (5,0,1,0,0,0)));
  (SchedulerInput (InSession 10 (Wake (0,0,2) 2)), SessionNotice 10 (Stale (0,0,2) 2));
  (SchedulerInput (InSession 10 (Arm (0,1,0))), SessionNotice 10 (Armed (0,1,0) 3));
  (SchedulerInput (InSession 10 (Wake (0,1,0) 0)), SessionNotice 10 (Stale (0,1,0) 0));
  (SchedulerInput (InSession 10 (Wake (0,1,0) 3)), SessionNotice 10 (Remaining (0,1,0) 3));
  (SchedulerInput (InSession 20 (Drive (Inject (3,0,1,77,-1)))), SessionNotice 20 (Protocol (1,3,0,1,77,-1)));
  (SchedulerInput (InSession 20 (DeliverFrom 20 0 (0,0,1,77,-1))), SessionNotice 20 (Protocol (2,0,0,0,0,0)));
  (SchedulerInput (InSession 20 (DeliverFrom 20 0 (3,0,1,77,-1))), SessionNotice 20 (Protocol (2,0,0,0,0,0)));
  (SchedulerInput (InSession 20 (Drive (Precommit 0 0 77))), SessionNotice 20 (Protocol (1,0,0,2,77,-1)));
  (SchedulerInput (InSession 20 (Drive (Inject (3,0,2,77,-1)))), SessionNotice 20 (Protocol (1,3,0,2,77,-1)));
  (SchedulerInput (InSession 20 (DeliverFrom 20 0 (0,0,2,77,-1))), SessionNotice 20 (Protocol (2,0,0,0,0,0)));
  (SchedulerInput (InSession 20 (DeliverFrom 20 0 (3,0,2,77,-1))), SessionNotice 20 (Protocol (2,0,0,0,0,0)));
  (SchedulerInput (InSession 20 (Drive (TryDecide 0 0 77))), SessionNotice 20 (Protocol (3,0,0,0,77,0)));
  (ClientInput (ReadClock), TimeRead 6)
].

op clock_check ['a] (step : 'a global_state -> global_command -> 'a global_state * shared_notice)
    (g : 'a global_state) (trace : (global_command * shared_notice) list) : bool =
  with trace = [] => true
  with trace = x :: xs =>
    let n = step g x.`1 in n.`2 = x.`2 /\ clock_check step n.`1 xs.

lemma real_clock_scenario : clock_check shared_real globals_empty clock_scenario.
proof. by cbv delta. qed.

lemma ideal_clock_scenario : clock_check shared_ideal globals_empty clock_scenario.
proof. by cbv delta. qed.
