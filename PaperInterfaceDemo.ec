require import AllCore Int List MultiRound MultiRoundSimulation SharedClock AddressedGExec ContextGExec PaperInterfaces.

op demo_policy : height_policy =
  ((fun v => v = 42 \/ v = 46),(fun r k => 2+r+k),(fun r => if r = 0 then 0 else 3)).
op members : application_config = ([0;3;1;2],[(0,5);(3,2);(1,1);(2,1)],[3]).
op open_demo_cmd = OpenPolicy 10 9 members demo_policy.
op open_demo = Environment open_demo_cmd.
op pulse p = Schedule (Activate 10 (Pulse p)).
op drive cmd = Schedule (Activate 10 (Drive cmd)).
op deliver p n = Schedule (DeliverId 10 9 p (10,9,n)).
op tick = Environment AdvanceReference.
op notify (n : local_notice) = Wrapped (SessionNotice 10 n).
op delivered = notify (Protocol (2,0,0,0,0,0)).
op published n (m : packet) = Announced [((10,9,n),(0,m));((10,9,n+1),(3,m));
                                 ((10,9,n+2),(1,m));((10,9,n+3),(2,m))].

op fixture : (address_input * address_notice) list = [
  (open_demo,Wrapped (SessionReady 10));
  (Environment (SubmitFrom (20,9,0) 10 9 42),Denied);
  (Environment (SubmitAt 10 9 0 42),Wrapped Refused);
  (Environment (SubmitFrom (10,9,0) 10 9 41),Wrapped (CandidateReceipt 10 9 0 0));
  (Environment (SubmitFrom (10,9,0) 10 9 42),Wrapped (CandidateReceipt 10 9 0 1));
  (drive (Propose 0 0),notify rejected);
  (Schedule (Activate 10 (Arm (1,0,0))),notify rejected);
  (pulse 1,notify (Armed (1,0,0) 0));
  (pulse 1,notify (Remaining (1,0,0) 0));
  (tick,Wrapped (TimeAdvanced 1));
  (pulse 1,notify (Remaining (1,0,0) 0));
  (pulse 0,published 0 (0,0,0,42,-1));
  (deliver 1 0,Denied);
  (deliver 0 0,delivered);
  (pulse 0,published 4 (0,0,1,42,-1));
  (drive (Inject (3,0,1,42,-1)),published 8 (3,0,1,42,-1));
  (deliver 0 4,delivered);
  (deliver 0 8,delivered);
  (pulse 0,published 12 (0,0,2,42,-1));
  (drive (Inject (3,0,2,42,-1)),published 16 (3,0,2,42,-1));
  (deliver 0 12,delivered);
  (deliver 0 16,delivered);
  (pulse 0,notify (Protocol (3,0,0,0,42,0)));
  (tick,Wrapped (TimeAdvanced 2));
  (pulse 1,published 20 (1,0,1,-1,-1));
  (Schedule (Activate 10 (Wake (1,0,0) 0)),notify rejected)
].

op observations ['w]
    (wire : 'w addressed_state -> address_input -> 'w addressed_state * address_notice)
    (s : 'w addressed_state) (requests : address_input list) : address_notice list =
  with requests = [] => []
  with requests = q :: qs =>
    let next = wire s q in next.`2 :: observations wire next.`1 qs.

lemma ideal_interface_checks :
  observations addressed_ideal addressed_empty (map fst fixture) = map snd fixture.
proof. by cbv delta. qed.

lemma real_interface_checks :
  observations addressed_real addressed_empty (map fst fixture) = map snd fixture.
proof. by cbv delta. qed.

op demo_honest (sid h : int) = if sid = 10 /\ h = 9 then [0;1;2] else [].
op published_prefix = map fst (take 12 fixture).
op served_prefix = published_prefix ++ [deliver 0 0;deliver 1 2;deliver 2 3;tick].
op missed_prefix = published_prefix ++ [tick].

lemma due_gossip_is_separate :
  gossip_prefix demo_honest 1 1 2 (service_trace addressed_ideal addressed_empty served_prefix) /\
  !gossip_prefix demo_honest 1 1 2 (service_trace addressed_ideal addressed_empty missed_prefix).
proof. by cbv delta. qed.

(* The interpreter uses proved equations for the same operations. *)
op port_submit = SubmitFrom (10,9,0) 10 9 42.
op real_open = (addressed_real addressed_empty open_demo).`1.
op ideal_open = (addressed_ideal addressed_empty open_demo).`1.
op real_submitted = (addressed_real real_open (Environment port_submit)).`1.
op ideal_submitted = (addressed_ideal ideal_open (Environment port_submit)).`1.

lemma real_open_route :
  addressed_real addressed_empty (Environment open_demo_cmd) =
  (real_open, Wrapped (SessionReady 10)).
proof. by cbv delta. qed.

lemma ideal_open_route :
  addressed_ideal addressed_empty (Environment open_demo_cmd) =
  (ideal_open, Wrapped (SessionReady 10)).
proof. by cbv delta. qed.

lemma real_submit_route :
  addressed_real real_open (Environment (SubmitFrom (10,9,0) 10 9 42)) =
  (real_submitted, Wrapped (CandidateReceipt 10 9 0 0)).
proof. by cbv delta. qed.

lemma ideal_submit_route :
  addressed_ideal ideal_open (Environment (SubmitFrom (10,9,0) 10 9 42)) =
  (ideal_submitted, Wrapped (CandidateReceipt 10 9 0 0)).
proof. by cbv delta. qed.

lemma real_pulse_route :
  (addressed_real real_submitted (Schedule (Activate 10 (Pulse 0)))).`2 =
  published 0 (0,0,0,42,-1).
proof. by cbv delta. qed.

lemma ideal_pulse_route :
  (addressed_ideal ideal_submitted (Schedule (Activate 10 (Pulse 0)))).`2 =
  published 0 (0,0,0,42,-1).
proof. by cbv delta. qed.

lemma receipt_target :
  env_reply_actor (Wrapped (CandidateReceipt 10 9 0 0)) = AdvActor.
proof. done. qed.

lemma publication_target :
  addressed_decision (published 0 (0,0,0,42,-1)) = false.
proof. done. qed.

hint rewrite binding_open : real_open_route ideal_open_route.
hint rewrite binding_submit : real_submit_route ideal_submit_route receipt_target.
hint rewrite binding_pulse : real_pulse_route ideal_pulse_route publication_target.
