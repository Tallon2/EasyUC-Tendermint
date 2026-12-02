require import AllCore List AddressedGExec MultiRound MultiRoundSimulation SharedClock.

(* Each expectation is explicit: delivery IDs are allocated within the
   session, then checked against height, recipient, and the original packet. *)
op address_scenario : (address_input * address_notice) list = [
  (Environment (OpenHeight 10 9 (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42)), Wrapped (SessionReady 10));
  (Environment (OpenHeight 20 9 (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 77)), Wrapped (SessionReady 20));
  (Environment (OpenHeight 10 10 (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 99)), Wrapped Refused);
  (Schedule (Activate 10 (Drive (Propose 0 0))), Announced [((10,9,0),(0,(0,0,0,42,-1)));((10,9,1),(3,(0,0,0,42,-1)));((10,9,2),(1,(0,0,0,42,-1)));((10,9,3),(2,(0,0,0,42,-1)))]);
  (Schedule (Activate 20 (Drive (Propose 0 0))), Announced [((20,9,0),(0,(0,0,0,77,-1)));((20,9,1),(3,(0,0,0,77,-1)));((20,9,2),(1,(0,0,0,77,-1)));((20,9,3),(2,(0,0,0,77,-1)))]);
  (Schedule (DeliverId 20 9 0 (10,9,0)), Denied);
  (Schedule (DeliverId 10 10 0 (10,9,0)), Denied);
  (Schedule (DeliverId 10 9 0 (10,10,0)), Denied);
  (Schedule (DeliverId 10 9 1 (10,9,0)), Denied);
  (Schedule (DeliverId 10 9 0 (10,9,99)), Denied);
  (Schedule (DeliverId 10 9 0 (10,9,(-1))), Denied);
  (Schedule (Activate 10 (DeliverFrom 10 0 (0,0,0,42,-1))), Denied);
  (Schedule (ForwardId 10 9 0 1 (10,9,0)), Denied);
  (Schedule (DeliverId 10 9 0 (10,9,0)), Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0))));
  (Schedule (ForwardId 10 9 1 0 (10,9,0)), Denied);
  (Schedule (ForwardId 10 9 0 99 (10,9,0)), Denied);
  (Schedule (ForwardId 10 9 0 1 (10,9,0)), Announced [((10,9,4),(1,(0,0,0,42,-1)))]);
  (Schedule (DeliverId 10 9 1 (10,9,4)), Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0))));
  (Schedule (DeliverId 20 9 0 (20,9,0)), Wrapped (SessionNotice 20 (Protocol (2,0,0,0,0,0))));
  (Environment (AdvanceReference), Wrapped (TimeAdvanced 1));
  (Schedule (ReadReference), Wrapped (TimeRead 1));
  (Schedule (Activate 10 (Drive (Inject (0,0,1,99,-1)))), Wrapped (SessionNotice 10 (Protocol (0,0,0,0,0,0))));
  (Schedule (Activate 10 (Drive (Prevote 0 0 42))), Announced [((10,9,5),(0,(0,0,1,42,-1)));((10,9,6),(3,(0,0,1,42,-1)));((10,9,7),(1,(0,0,1,42,-1)));((10,9,8),(2,(0,0,1,42,-1)))]);
  (Schedule (DeliverId 10 9 1 (10,9,7)), Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0))));
  (Schedule (ForwardId 10 9 1 0 (10,9,7)), Announced [((10,9,9),(0,(0,0,1,42,-1)))]);
  (Schedule (DeliverId 10 9 0 (10,9,9)), Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0))));
  (Schedule (DeliverId 10 9 0 (10,9,5)), Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0))));
  (Schedule (DeliverId 10 9 0 (10,9,5)), Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0))));
  (Schedule (Activate 10 (Drive (Precommit 0 0 42))), Wrapped (SessionNotice 10 (Protocol (0,0,0,0,0,0))));
  (Schedule (Activate 10 (Drive (Inject (3,0,1,42,-1)))), Announced [((10,9,10),(0,(3,0,1,42,-1)));((10,9,11),(3,(3,0,1,42,-1)));((10,9,12),(1,(3,0,1,42,-1)));((10,9,13),(2,(3,0,1,42,-1)))]);
  (Schedule (DeliverId 10 9 0 (10,9,10)), Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0))));
  (Schedule (Activate 10 (Drive (Precommit 0 0 42))), Announced [((10,9,14),(0,(0,0,2,42,-1)));((10,9,15),(3,(0,0,2,42,-1)));((10,9,16),(1,(0,0,2,42,-1)));((10,9,17),(2,(0,0,2,42,-1)))]);
  (Schedule (Activate 10 (Drive (Inject (3,0,2,42,-1)))), Announced [((10,9,18),(0,(3,0,2,42,-1)));((10,9,19),(3,(3,0,2,42,-1)));((10,9,20),(1,(3,0,2,42,-1)));((10,9,21),(2,(3,0,2,42,-1)))]);
  (Schedule (DeliverId 10 9 0 (10,9,14)), Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0))));
  (Schedule (DeliverId 10 9 0 (10,9,18)), Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0))));
  (Schedule (Activate 10 (Drive (TryDecide 0 0 42))), Wrapped (SessionNotice 10 (Protocol (3,0,0,0,42,0))));
  (Environment (GetReference), Wrapped (TimeRead 1))
].

op address_check ['a] (step : 'a addressed_state -> address_input -> 'a addressed_state * address_notice)
    (s : 'a addressed_state) (trace : (address_input * address_notice) list) : bool =
  with trace = [] => true
  with trace = x :: xs =>
    let n = step s x.`1 in n.`2 = x.`2 /\ address_check step n.`1 xs.

lemma real_address_scenario : address_check addressed_real addressed_empty address_scenario.
proof. by cbv delta. qed.

lemma ideal_address_scenario : address_check addressed_ideal addressed_empty address_scenario.
proof. by cbv delta. qed.
