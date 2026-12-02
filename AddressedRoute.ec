require import AllCore List AddressedGExec AddressedDemo MultiRound MultiRoundSimulation SharedClock.

(* Interpreter rewrites are computed from the production transitions.
   One command's hints are loaded at a time. *)
op addressing_prefix ['a]
    (step : 'a addressed_state -> address_input -> 'a addressed_state * address_notice) n =
  foldl (fun s (x : address_input * address_notice) => (step s x.`1).`1)
    addressed_empty (take n address_scenario).

op address_real_prefix = addressing_prefix addressed_real.
op address_ideal_prefix = addressing_prefix addressed_ideal.

lemma address_real_01 :
  addressed_real addressed_empty (Environment (OpenHeight 10 9 (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42))) = (address_real_prefix 1,Wrapped (SessionReady 10)).
proof. by cbv delta. qed.

lemma address_ideal_01 :
  addressed_ideal addressed_empty (Environment (OpenHeight 10 9 (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42))) = (address_ideal_prefix 1,Wrapped (SessionReady 10)).
proof. by cbv delta. qed.

lemma address_real_02 :
  addressed_real (address_real_prefix 1) (Environment (OpenHeight 20 9 (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 77))) = (address_real_prefix 2,Wrapped (SessionReady 20)).
proof. by cbv delta. qed.

lemma address_ideal_02 :
  addressed_ideal (address_ideal_prefix 1) (Environment (OpenHeight 20 9 (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 77))) = (address_ideal_prefix 2,Wrapped (SessionReady 20)).
proof. by cbv delta. qed.

lemma address_real_03 :
  addressed_real (address_real_prefix 2) (Environment (OpenHeight 10 10 (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 99))) = (address_real_prefix 3,Wrapped Refused).
proof. by cbv delta. qed.

lemma address_ideal_03 :
  addressed_ideal (address_ideal_prefix 2) (Environment (OpenHeight 10 10 (legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 99))) = (address_ideal_prefix 3,Wrapped Refused).
proof. by cbv delta. qed.

lemma address_real_04 :
  addressed_real (address_real_prefix 3) (Schedule (Activate 10 (Drive (Propose 0 0)))) = (address_real_prefix 4,Announced [((10,9,0),(0,(0,0,0,42,-1)));((10,9,1),(3,(0,0,0,42,-1)));((10,9,2),(1,(0,0,0,42,-1)));((10,9,3),(2,(0,0,0,42,-1)))]).
proof. by cbv delta. qed.

lemma address_ideal_04 :
  addressed_ideal (address_ideal_prefix 3) (Schedule (Activate 10 (Drive (Propose 0 0)))) = (address_ideal_prefix 4,Announced [((10,9,0),(0,(0,0,0,42,-1)));((10,9,1),(3,(0,0,0,42,-1)));((10,9,2),(1,(0,0,0,42,-1)));((10,9,3),(2,(0,0,0,42,-1)))]).
proof. by cbv delta. qed.

lemma address_output_04 : addressed_decision (Announced [((10,9,0),(0,(0,0,0,42,-1)));((10,9,1),(3,(0,0,0,42,-1)));((10,9,2),(1,(0,0,0,42,-1)));((10,9,3),(2,(0,0,0,42,-1)))]) = false.
proof. by cbv delta. qed.

lemma address_real_05 :
  addressed_real (address_real_prefix 4) (Schedule (Activate 20 (Drive (Propose 0 0)))) = (address_real_prefix 5,Announced [((20,9,0),(0,(0,0,0,77,-1)));((20,9,1),(3,(0,0,0,77,-1)));((20,9,2),(1,(0,0,0,77,-1)));((20,9,3),(2,(0,0,0,77,-1)))]).
proof. by cbv delta. qed.

lemma address_ideal_05 :
  addressed_ideal (address_ideal_prefix 4) (Schedule (Activate 20 (Drive (Propose 0 0)))) = (address_ideal_prefix 5,Announced [((20,9,0),(0,(0,0,0,77,-1)));((20,9,1),(3,(0,0,0,77,-1)));((20,9,2),(1,(0,0,0,77,-1)));((20,9,3),(2,(0,0,0,77,-1)))]).
proof. by cbv delta. qed.

lemma address_output_05 : addressed_decision (Announced [((20,9,0),(0,(0,0,0,77,-1)));((20,9,1),(3,(0,0,0,77,-1)));((20,9,2),(1,(0,0,0,77,-1)));((20,9,3),(2,(0,0,0,77,-1)))]) = false.
proof. by cbv delta. qed.

lemma address_real_06 :
  addressed_real (address_real_prefix 5) (Schedule (DeliverId 20 9 0 (10,9,0))) = (address_real_prefix 6,Denied).
proof. by cbv delta. qed.

lemma address_ideal_06 :
  addressed_ideal (address_ideal_prefix 5) (Schedule (DeliverId 20 9 0 (10,9,0))) = (address_ideal_prefix 6,Denied).
proof. by cbv delta. qed.

lemma address_output_06 : addressed_decision (Denied) = false.
proof. by cbv delta. qed.

lemma address_real_07 :
  addressed_real (address_real_prefix 6) (Schedule (DeliverId 10 10 0 (10,9,0))) = (address_real_prefix 7,Denied).
proof. by cbv delta. qed.

lemma address_ideal_07 :
  addressed_ideal (address_ideal_prefix 6) (Schedule (DeliverId 10 10 0 (10,9,0))) = (address_ideal_prefix 7,Denied).
proof. by cbv delta. qed.

lemma address_output_07 : addressed_decision (Denied) = false.
proof. by cbv delta. qed.

lemma address_real_08 :
  addressed_real (address_real_prefix 7) (Schedule (DeliverId 10 9 0 (10,10,0))) = (address_real_prefix 8,Denied).
proof. by cbv delta. qed.

lemma address_ideal_08 :
  addressed_ideal (address_ideal_prefix 7) (Schedule (DeliverId 10 9 0 (10,10,0))) = (address_ideal_prefix 8,Denied).
proof. by cbv delta. qed.

lemma address_output_08 : addressed_decision (Denied) = false.
proof. by cbv delta. qed.

lemma address_real_09 :
  addressed_real (address_real_prefix 8) (Schedule (DeliverId 10 9 1 (10,9,0))) = (address_real_prefix 9,Denied).
proof. by cbv delta. qed.

lemma address_ideal_09 :
  addressed_ideal (address_ideal_prefix 8) (Schedule (DeliverId 10 9 1 (10,9,0))) = (address_ideal_prefix 9,Denied).
proof. by cbv delta. qed.

lemma address_output_09 : addressed_decision (Denied) = false.
proof. by cbv delta. qed.

lemma address_real_10 :
  addressed_real (address_real_prefix 9) (Schedule (DeliverId 10 9 0 (10,9,99))) = (address_real_prefix 10,Denied).
proof. by cbv delta. qed.

lemma address_ideal_10 :
  addressed_ideal (address_ideal_prefix 9) (Schedule (DeliverId 10 9 0 (10,9,99))) = (address_ideal_prefix 10,Denied).
proof. by cbv delta. qed.

lemma address_output_10 : addressed_decision (Denied) = false.
proof. by cbv delta. qed.

lemma address_real_11 :
  addressed_real (address_real_prefix 10) (Schedule (DeliverId 10 9 0 (10,9,(-1)))) = (address_real_prefix 11,Denied).
proof. by cbv delta. qed.

lemma address_ideal_11 :
  addressed_ideal (address_ideal_prefix 10) (Schedule (DeliverId 10 9 0 (10,9,(-1)))) = (address_ideal_prefix 11,Denied).
proof. by cbv delta. qed.

lemma address_output_11 : addressed_decision (Denied) = false.
proof. by cbv delta. qed.

lemma address_real_12 :
  addressed_real (address_real_prefix 11) (Schedule (Activate 10 (DeliverFrom 10 0 (0,0,0,42,-1)))) = (address_real_prefix 12,Denied).
proof. by cbv delta. qed.

lemma address_ideal_12 :
  addressed_ideal (address_ideal_prefix 11) (Schedule (Activate 10 (DeliverFrom 10 0 (0,0,0,42,-1)))) = (address_ideal_prefix 12,Denied).
proof. by cbv delta. qed.

lemma address_output_12 : addressed_decision (Denied) = false.
proof. by cbv delta. qed.

lemma address_real_13 :
  addressed_real (address_real_prefix 12) (Schedule (ForwardId 10 9 0 1 (10,9,0))) = (address_real_prefix 13,Denied).
proof. by cbv delta. qed.

lemma address_ideal_13 :
  addressed_ideal (address_ideal_prefix 12) (Schedule (ForwardId 10 9 0 1 (10,9,0))) = (address_ideal_prefix 13,Denied).
proof. by cbv delta. qed.

lemma address_output_13 : addressed_decision (Denied) = false.
proof. by cbv delta. qed.

lemma address_real_14 :
  addressed_real (address_real_prefix 13) (Schedule (DeliverId 10 9 0 (10,9,0))) = (address_real_prefix 14,Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0)))).
proof. by cbv delta. qed.

lemma address_ideal_14 :
  addressed_ideal (address_ideal_prefix 13) (Schedule (DeliverId 10 9 0 (10,9,0))) = (address_ideal_prefix 14,Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0)))).
proof. by cbv delta. qed.

lemma address_output_14 : addressed_decision (Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0)))) = false.
proof. by cbv delta. qed.

lemma address_real_15 :
  addressed_real (address_real_prefix 14) (Schedule (ForwardId 10 9 1 0 (10,9,0))) = (address_real_prefix 15,Denied).
proof. by cbv delta. qed.

lemma address_ideal_15 :
  addressed_ideal (address_ideal_prefix 14) (Schedule (ForwardId 10 9 1 0 (10,9,0))) = (address_ideal_prefix 15,Denied).
proof. by cbv delta. qed.

lemma address_output_15 : addressed_decision (Denied) = false.
proof. by cbv delta. qed.

lemma address_real_16 :
  addressed_real (address_real_prefix 15) (Schedule (ForwardId 10 9 0 99 (10,9,0))) = (address_real_prefix 16,Denied).
proof. by cbv delta. qed.

lemma address_ideal_16 :
  addressed_ideal (address_ideal_prefix 15) (Schedule (ForwardId 10 9 0 99 (10,9,0))) = (address_ideal_prefix 16,Denied).
proof. by cbv delta. qed.

lemma address_output_16 : addressed_decision (Denied) = false.
proof. by cbv delta. qed.

lemma address_real_17 :
  addressed_real (address_real_prefix 16) (Schedule (ForwardId 10 9 0 1 (10,9,0))) = (address_real_prefix 17,Announced [((10,9,4),(1,(0,0,0,42,-1)))]).
proof. by cbv delta. qed.

lemma address_ideal_17 :
  addressed_ideal (address_ideal_prefix 16) (Schedule (ForwardId 10 9 0 1 (10,9,0))) = (address_ideal_prefix 17,Announced [((10,9,4),(1,(0,0,0,42,-1)))]).
proof. by cbv delta. qed.

lemma address_output_17 : addressed_decision (Announced [((10,9,4),(1,(0,0,0,42,-1)))]) = false.
proof. by cbv delta. qed.

lemma address_real_18 :
  addressed_real (address_real_prefix 17) (Schedule (DeliverId 10 9 1 (10,9,4))) = (address_real_prefix 18,Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0)))).
proof. by cbv delta. qed.

lemma address_ideal_18 :
  addressed_ideal (address_ideal_prefix 17) (Schedule (DeliverId 10 9 1 (10,9,4))) = (address_ideal_prefix 18,Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0)))).
proof. by cbv delta. qed.

lemma address_output_18 : addressed_decision (Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0)))) = false.
proof. by cbv delta. qed.

lemma address_real_19 :
  addressed_real (address_real_prefix 18) (Schedule (DeliverId 20 9 0 (20,9,0))) = (address_real_prefix 19,Wrapped (SessionNotice 20 (Protocol (2,0,0,0,0,0)))).
proof. by cbv delta. qed.

lemma address_ideal_19 :
  addressed_ideal (address_ideal_prefix 18) (Schedule (DeliverId 20 9 0 (20,9,0))) = (address_ideal_prefix 19,Wrapped (SessionNotice 20 (Protocol (2,0,0,0,0,0)))).
proof. by cbv delta. qed.

lemma address_output_19 : addressed_decision (Wrapped (SessionNotice 20 (Protocol (2,0,0,0,0,0)))) = false.
proof. by cbv delta. qed.

lemma address_real_20 :
  addressed_real (address_real_prefix 19) (Environment (AdvanceReference)) = (address_real_prefix 20,Wrapped (TimeAdvanced 1)).
proof. by cbv delta. qed.

lemma address_ideal_20 :
  addressed_ideal (address_ideal_prefix 19) (Environment (AdvanceReference)) = (address_ideal_prefix 20,Wrapped (TimeAdvanced 1)).
proof. by cbv delta. qed.

lemma address_real_21 :
  addressed_real (address_real_prefix 20) (Schedule (ReadReference)) = (address_real_prefix 21,Wrapped (TimeRead 1)).
proof. by cbv delta. qed.

lemma address_ideal_21 :
  addressed_ideal (address_ideal_prefix 20) (Schedule (ReadReference)) = (address_ideal_prefix 21,Wrapped (TimeRead 1)).
proof. by cbv delta. qed.

lemma address_output_21 : addressed_decision (Wrapped (TimeRead 1)) = false.
proof. by cbv delta. qed.

lemma address_real_22 :
  addressed_real (address_real_prefix 21) (Schedule (Activate 10 (Drive (Inject (0,0,1,99,-1))))) = (address_real_prefix 22,Wrapped (SessionNotice 10 (Protocol (0,0,0,0,0,0)))).
proof. by cbv delta. qed.

lemma address_ideal_22 :
  addressed_ideal (address_ideal_prefix 21) (Schedule (Activate 10 (Drive (Inject (0,0,1,99,-1))))) = (address_ideal_prefix 22,Wrapped (SessionNotice 10 (Protocol (0,0,0,0,0,0)))).
proof. by cbv delta. qed.

lemma address_output_22 : addressed_decision (Wrapped (SessionNotice 10 (Protocol (0,0,0,0,0,0)))) = false.
proof. by cbv delta. qed.

lemma address_real_23 :
  addressed_real (address_real_prefix 22) (Schedule (Activate 10 (Drive (Prevote 0 0 42)))) = (address_real_prefix 23,Announced [((10,9,5),(0,(0,0,1,42,-1)));((10,9,6),(3,(0,0,1,42,-1)));((10,9,7),(1,(0,0,1,42,-1)));((10,9,8),(2,(0,0,1,42,-1)))]).
proof. by cbv delta. qed.

lemma address_ideal_23 :
  addressed_ideal (address_ideal_prefix 22) (Schedule (Activate 10 (Drive (Prevote 0 0 42)))) = (address_ideal_prefix 23,Announced [((10,9,5),(0,(0,0,1,42,-1)));((10,9,6),(3,(0,0,1,42,-1)));((10,9,7),(1,(0,0,1,42,-1)));((10,9,8),(2,(0,0,1,42,-1)))]).
proof. by cbv delta. qed.

lemma address_output_23 : addressed_decision (Announced [((10,9,5),(0,(0,0,1,42,-1)));((10,9,6),(3,(0,0,1,42,-1)));((10,9,7),(1,(0,0,1,42,-1)));((10,9,8),(2,(0,0,1,42,-1)))]) = false.
proof. by cbv delta. qed.

lemma address_real_24 :
  addressed_real (address_real_prefix 23) (Schedule (DeliverId 10 9 1 (10,9,7))) = (address_real_prefix 24,Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0)))).
proof. by cbv delta. qed.

lemma address_ideal_24 :
  addressed_ideal (address_ideal_prefix 23) (Schedule (DeliverId 10 9 1 (10,9,7))) = (address_ideal_prefix 24,Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0)))).
proof. by cbv delta. qed.

lemma address_output_24 : addressed_decision (Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0)))) = false.
proof. by cbv delta. qed.

lemma address_real_25 :
  addressed_real (address_real_prefix 24) (Schedule (ForwardId 10 9 1 0 (10,9,7))) = (address_real_prefix 25,Announced [((10,9,9),(0,(0,0,1,42,-1)))]).
proof. by cbv delta. qed.

lemma address_ideal_25 :
  addressed_ideal (address_ideal_prefix 24) (Schedule (ForwardId 10 9 1 0 (10,9,7))) = (address_ideal_prefix 25,Announced [((10,9,9),(0,(0,0,1,42,-1)))]).
proof. by cbv delta. qed.

lemma address_output_25 : addressed_decision (Announced [((10,9,9),(0,(0,0,1,42,-1)))]) = false.
proof. by cbv delta. qed.

lemma address_real_26 :
  addressed_real (address_real_prefix 25) (Schedule (DeliverId 10 9 0 (10,9,9))) = (address_real_prefix 26,Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0)))).
proof. by cbv delta. qed.

lemma address_ideal_26 :
  addressed_ideal (address_ideal_prefix 25) (Schedule (DeliverId 10 9 0 (10,9,9))) = (address_ideal_prefix 26,Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0)))).
proof. by cbv delta. qed.

lemma address_output_26 : addressed_decision (Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0)))) = false.
proof. by cbv delta. qed.

lemma address_real_27 :
  addressed_real (address_real_prefix 26) (Schedule (DeliverId 10 9 0 (10,9,5))) = (address_real_prefix 27,Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0)))).
proof. by cbv delta. qed.

lemma address_ideal_27 :
  addressed_ideal (address_ideal_prefix 26) (Schedule (DeliverId 10 9 0 (10,9,5))) = (address_ideal_prefix 27,Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0)))).
proof. by cbv delta. qed.

lemma address_output_27 : addressed_decision (Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0)))) = false.
proof. by cbv delta. qed.

lemma address_real_28 :
  addressed_real (address_real_prefix 27) (Schedule (DeliverId 10 9 0 (10,9,5))) = (address_real_prefix 28,Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0)))).
proof. by cbv delta. qed.

lemma address_ideal_28 :
  addressed_ideal (address_ideal_prefix 27) (Schedule (DeliverId 10 9 0 (10,9,5))) = (address_ideal_prefix 28,Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0)))).
proof. by cbv delta. qed.

lemma address_output_28 : addressed_decision (Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0)))) = false.
proof. by cbv delta. qed.

lemma address_real_29 :
  addressed_real (address_real_prefix 28) (Schedule (Activate 10 (Drive (Precommit 0 0 42)))) = (address_real_prefix 29,Wrapped (SessionNotice 10 (Protocol (0,0,0,0,0,0)))).
proof. by cbv delta. qed.

lemma address_ideal_29 :
  addressed_ideal (address_ideal_prefix 28) (Schedule (Activate 10 (Drive (Precommit 0 0 42)))) = (address_ideal_prefix 29,Wrapped (SessionNotice 10 (Protocol (0,0,0,0,0,0)))).
proof. by cbv delta. qed.

lemma address_output_29 : addressed_decision (Wrapped (SessionNotice 10 (Protocol (0,0,0,0,0,0)))) = false.
proof. by cbv delta. qed.

lemma address_real_30 :
  addressed_real (address_real_prefix 29) (Schedule (Activate 10 (Drive (Inject (3,0,1,42,-1))))) = (address_real_prefix 30,Announced [((10,9,10),(0,(3,0,1,42,-1)));((10,9,11),(3,(3,0,1,42,-1)));((10,9,12),(1,(3,0,1,42,-1)));((10,9,13),(2,(3,0,1,42,-1)))]).
proof. by cbv delta. qed.

lemma address_ideal_30 :
  addressed_ideal (address_ideal_prefix 29) (Schedule (Activate 10 (Drive (Inject (3,0,1,42,-1))))) = (address_ideal_prefix 30,Announced [((10,9,10),(0,(3,0,1,42,-1)));((10,9,11),(3,(3,0,1,42,-1)));((10,9,12),(1,(3,0,1,42,-1)));((10,9,13),(2,(3,0,1,42,-1)))]).
proof. by cbv delta. qed.

lemma address_output_30 : addressed_decision (Announced [((10,9,10),(0,(3,0,1,42,-1)));((10,9,11),(3,(3,0,1,42,-1)));((10,9,12),(1,(3,0,1,42,-1)));((10,9,13),(2,(3,0,1,42,-1)))]) = false.
proof. by cbv delta. qed.

lemma address_real_31 :
  addressed_real (address_real_prefix 30) (Schedule (DeliverId 10 9 0 (10,9,10))) = (address_real_prefix 31,Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0)))).
proof. by cbv delta. qed.

lemma address_ideal_31 :
  addressed_ideal (address_ideal_prefix 30) (Schedule (DeliverId 10 9 0 (10,9,10))) = (address_ideal_prefix 31,Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0)))).
proof. by cbv delta. qed.

lemma address_output_31 : addressed_decision (Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0)))) = false.
proof. by cbv delta. qed.

lemma address_real_32 :
  addressed_real (address_real_prefix 31) (Schedule (Activate 10 (Drive (Precommit 0 0 42)))) = (address_real_prefix 32,Announced [((10,9,14),(0,(0,0,2,42,-1)));((10,9,15),(3,(0,0,2,42,-1)));((10,9,16),(1,(0,0,2,42,-1)));((10,9,17),(2,(0,0,2,42,-1)))]).
proof. by cbv delta. qed.

lemma address_ideal_32 :
  addressed_ideal (address_ideal_prefix 31) (Schedule (Activate 10 (Drive (Precommit 0 0 42)))) = (address_ideal_prefix 32,Announced [((10,9,14),(0,(0,0,2,42,-1)));((10,9,15),(3,(0,0,2,42,-1)));((10,9,16),(1,(0,0,2,42,-1)));((10,9,17),(2,(0,0,2,42,-1)))]).
proof. by cbv delta. qed.

lemma address_output_32 : addressed_decision (Announced [((10,9,14),(0,(0,0,2,42,-1)));((10,9,15),(3,(0,0,2,42,-1)));((10,9,16),(1,(0,0,2,42,-1)));((10,9,17),(2,(0,0,2,42,-1)))]) = false.
proof. by cbv delta. qed.

lemma address_real_33 :
  addressed_real (address_real_prefix 32) (Schedule (Activate 10 (Drive (Inject (3,0,2,42,-1))))) = (address_real_prefix 33,Announced [((10,9,18),(0,(3,0,2,42,-1)));((10,9,19),(3,(3,0,2,42,-1)));((10,9,20),(1,(3,0,2,42,-1)));((10,9,21),(2,(3,0,2,42,-1)))]).
proof. by cbv delta. qed.

lemma address_ideal_33 :
  addressed_ideal (address_ideal_prefix 32) (Schedule (Activate 10 (Drive (Inject (3,0,2,42,-1))))) = (address_ideal_prefix 33,Announced [((10,9,18),(0,(3,0,2,42,-1)));((10,9,19),(3,(3,0,2,42,-1)));((10,9,20),(1,(3,0,2,42,-1)));((10,9,21),(2,(3,0,2,42,-1)))]).
proof. by cbv delta. qed.

lemma address_output_33 : addressed_decision (Announced [((10,9,18),(0,(3,0,2,42,-1)));((10,9,19),(3,(3,0,2,42,-1)));((10,9,20),(1,(3,0,2,42,-1)));((10,9,21),(2,(3,0,2,42,-1)))]) = false.
proof. by cbv delta. qed.

lemma address_real_34 :
  addressed_real (address_real_prefix 33) (Schedule (DeliverId 10 9 0 (10,9,14))) = (address_real_prefix 34,Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0)))).
proof. by cbv delta. qed.

lemma address_ideal_34 :
  addressed_ideal (address_ideal_prefix 33) (Schedule (DeliverId 10 9 0 (10,9,14))) = (address_ideal_prefix 34,Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0)))).
proof. by cbv delta. qed.

lemma address_output_34 : addressed_decision (Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0)))) = false.
proof. by cbv delta. qed.

lemma address_real_35 :
  addressed_real (address_real_prefix 34) (Schedule (DeliverId 10 9 0 (10,9,18))) = (address_real_prefix 35,Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0)))).
proof. by cbv delta. qed.

lemma address_ideal_35 :
  addressed_ideal (address_ideal_prefix 34) (Schedule (DeliverId 10 9 0 (10,9,18))) = (address_ideal_prefix 35,Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0)))).
proof. by cbv delta. qed.

lemma address_output_35 : addressed_decision (Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0)))) = false.
proof. by cbv delta. qed.

lemma address_real_36 :
  addressed_real (address_real_prefix 35) (Schedule (Activate 10 (Drive (TryDecide 0 0 42)))) = (address_real_prefix 36,Wrapped (SessionNotice 10 (Protocol (3,0,0,0,42,0)))).
proof. by cbv delta. qed.

lemma address_ideal_36 :
  addressed_ideal (address_ideal_prefix 35) (Schedule (Activate 10 (Drive (TryDecide 0 0 42)))) = (address_ideal_prefix 36,Wrapped (SessionNotice 10 (Protocol (3,0,0,0,42,0)))).
proof. by cbv delta. qed.

lemma address_output_36 : addressed_decision (Wrapped (SessionNotice 10 (Protocol (3,0,0,0,42,0)))) = true.
proof. by cbv delta. qed.

lemma address_real_37 :
  addressed_real (address_real_prefix 36) (Environment (GetReference)) = (address_real_prefix 37,Wrapped (TimeRead 1)).
proof. by cbv delta. qed.

lemma address_ideal_37 :
  addressed_ideal (address_ideal_prefix 36) (Environment (GetReference)) = (address_ideal_prefix 37,Wrapped (TimeRead 1)).
proof. by cbv delta. qed.

hint rewrite address_route_01 : address_real_01 address_ideal_01.
hint rewrite address_route_02 : address_real_02 address_ideal_02.
hint rewrite address_route_03 : address_real_03 address_ideal_03.
hint rewrite address_route_04 : address_real_04 address_ideal_04 address_output_04.
hint rewrite address_route_05 : address_real_05 address_ideal_05 address_output_05.
hint rewrite address_route_06 : address_real_06 address_ideal_06 address_output_06.
hint rewrite address_route_07 : address_real_07 address_ideal_07 address_output_07.
hint rewrite address_route_08 : address_real_08 address_ideal_08 address_output_08.
hint rewrite address_route_09 : address_real_09 address_ideal_09 address_output_09.
hint rewrite address_route_10 : address_real_10 address_ideal_10 address_output_10.
hint rewrite address_route_11 : address_real_11 address_ideal_11 address_output_11.
hint rewrite address_route_12 : address_real_12 address_ideal_12 address_output_12.
hint rewrite address_route_13 : address_real_13 address_ideal_13 address_output_13.
hint rewrite address_route_14 : address_real_14 address_ideal_14 address_output_14.
hint rewrite address_route_15 : address_real_15 address_ideal_15 address_output_15.
hint rewrite address_route_16 : address_real_16 address_ideal_16 address_output_16.
hint rewrite address_route_17 : address_real_17 address_ideal_17 address_output_17.
hint rewrite address_route_18 : address_real_18 address_ideal_18 address_output_18.
hint rewrite address_route_19 : address_real_19 address_ideal_19 address_output_19.
hint rewrite address_route_20 : address_real_20 address_ideal_20.
hint rewrite address_route_21 : address_real_21 address_ideal_21 address_output_21.
hint rewrite address_route_22 : address_real_22 address_ideal_22 address_output_22.
hint rewrite address_route_23 : address_real_23 address_ideal_23 address_output_23.
hint rewrite address_route_24 : address_real_24 address_ideal_24 address_output_24.
hint rewrite address_route_25 : address_real_25 address_ideal_25 address_output_25.
hint rewrite address_route_26 : address_real_26 address_ideal_26 address_output_26.
hint rewrite address_route_27 : address_real_27 address_ideal_27 address_output_27.
hint rewrite address_route_28 : address_real_28 address_ideal_28 address_output_28.
hint rewrite address_route_29 : address_real_29 address_ideal_29 address_output_29.
hint rewrite address_route_30 : address_real_30 address_ideal_30 address_output_30.
hint rewrite address_route_31 : address_real_31 address_ideal_31 address_output_31.
hint rewrite address_route_32 : address_real_32 address_ideal_32 address_output_32.
hint rewrite address_route_33 : address_real_33 address_ideal_33 address_output_33.
hint rewrite address_route_34 : address_real_34 address_ideal_34 address_output_34.
hint rewrite address_route_35 : address_real_35 address_ideal_35 address_output_35.
hint rewrite address_route_36 : address_real_36 address_ideal_36 address_output_36.
hint rewrite address_route_37 : address_real_37 address_ideal_37.
