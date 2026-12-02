require import AllCore Int List SharedClock MultiRound MultiRoundSimulation AddressedGExec ContextGExec.

op example_config : mr_config = legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42.
op public_time_one = Wrapped (TimeRead 1).
op decided_42 = Wrapped (SessionNotice 10 (Protocol (3,0,0,0,42,0))).
op no_envelope : envelope = ((0,0,0),dummy_packet).

op example_z (s : int) (msg : int signal) : int * int env_action =
  with msg = Boot => (1,EnvWire (OpenHeight 10 9 example_config))
  with msg = FromAdv n =>
    if s = 3 /\ n = 195 then (4,EnvToAdv 12) else (s,Halt false)
  with msg = WireReply out =>
    if s = 1 /\ out = Wrapped (SessionReady 10) then (2,EnvWire AdvanceReference)
    else if s = 2 /\ out = Wrapped (TimeAdvanced 1) then (3,EnvToAux 7 40)
    else if s = 4 /\ out = decided_42 then (5,Halt true)
    else (s,Halt false)
  with msg = FromEnv _ => (s,Halt false)
  with msg = FromAux _ _ => (s,Halt false)
  with msg = AdvYield => (s,Halt false)
  with msg = OwnerBound _ => (s,Halt false).

(* Two externally defined machines start with different private states.
   Both read the same reference clock before passing control. *)
op example_x (sid s : int) (msg : int signal) : int * int aux_action =
  with msg = FromEnv n =>
    if sid = 7 then (s+n,AuxReadClock) else (s,AuxToEnv 0)
  with msg = FromAux from n =>
    if sid = 8 /\ from = 7 then (s+n,AuxReadClock) else (s,AuxToEnv 0)
  with msg = WireReply out =>
    if out = public_time_one then
      (s,if sid = 7 then AuxToAux 8 (s+1) else AuxToAdv (s+1))
    else (s,AuxToEnv 0)
  with msg = Boot => (s,AuxToEnv 0)
  with msg = FromAdv _ => (s,AuxToEnv 0)
  with msg = AdvYield => (s,AuxToEnv 0)
  with msg = OwnerBound _ => (s,AuxToEnv 0).

op publish_example n (msg : packet) =
  Announced [((10,9,n),(0,msg));((10,9,n+1),(3,msg));
             ((10,9,n+2),(1,msg));((10,9,n+3),(2,msg))].
op example_delivery n = DeliverId 10 9 0 (10,9,n).
op example_drive cmd = Activate 10 (Drive cmd).
op delivered_notice = Wrapped (SessionNotice 10 (Protocol (2,0,0,0,0,0))).

(* The environment and auxiliaries do not give A any validator state.
   Its commands are chosen in response to the public clock and network
   replies, and the initial proposal delivery uses the announced ID. *)
op expected_wire : (address_schedule * address_notice) list = [
  (ReadReference,public_time_one);
  (example_drive (Propose 0 0),publish_example 0 (0,0,0,42,-1));
  (example_delivery 0,delivered_notice);
  (example_drive (Prevote 0 0 42),publish_example 4 (0,0,1,42,-1));
  (example_drive (Inject (3,0,1,42,-1)),publish_example 8 (3,0,1,42,-1));
  (example_delivery 4,delivered_notice);
  (example_delivery 8,delivered_notice);
  (example_drive (Precommit 0 0 42),publish_example 12 (0,0,2,42,-1));
  (example_drive (Inject (3,0,2,42,-1)),publish_example 16 (3,0,2,42,-1));
  (example_delivery 12,delivered_notice);
  (example_delivery 16,delivered_notice);
  (example_drive (TryDecide 0 0 42),decided_42)
].
op first_delivery (out : address_notice) : address_schedule =
  with out = Announced records => DeliverId 10 9 0 (nth no_envelope records 0).`1
  with out = Wrapped _ => ReadReference
  with out = Denied => ReadReference.

op example_a (s : int) (msg : int signal) : int * int adv_action =
  with msg = FromAux sid n =>
    if sid = 8 then (s+n,AdvToEnv (s+n)) else (s,Yield)
  with msg = FromEnv n =>
    if s = 195 /\ n = 12 then (0,AdvWire ReadReference) else (s,Yield)
  with msg = WireReply out =>
    let row = nth (ReadReference,Denied) expected_wire s in
    if out <> row.`2 \/ !(0 <= s /\ s+1 < size expected_wire) then (s,Yield)
    else
      let next = nth (ReadReference,Denied) expected_wire (s+1) in
      (s+1,AdvWire (if s = 1 then first_delivery out else next.`1))
  with msg = Boot => (s,Yield)
  with msg = FromAdv _ => (s,Yield)
  with msg = AdvYield => (s,Yield)
  with msg = OwnerBound _ => (s,Yield).

op example_initial : int * int * (int -> int) = (0,3,fun sid => sid * 10).
op real_example budget = real_context_run example_z example_a example_x example_initial budget.
op ideal_example budget = ideal_context_run example_z example_a example_x example_initial budget.

(* Keep the concrete runner executable by folding over unit activations.
   The lemma below identifies that fold with the theorem's iter operator. *)
lemma fold_unit_iter ['s] (step : 's -> 's) (xs : unit list) (s : 's) :
  foldl (fun st _ => step st) s xs = iter (size xs) step s.
proof.
elim: xs s => [|u xs ih] s /=; first by rewrite iter0.
by rewrite ih addzC iterSr // size_ge0.
qed.

op activation_tokens = [
  ();();();();();();();();();();
  ();();();();();();();();();();
  ();();()
].
op replay ['s] (step : 's -> 's) (s : 's) n =
  foldl (fun st _ => step st) s (take n activation_tokens).

lemma replay21 ['s] (step : 's -> 's) (s : 's) : iter 21 step s = replay step s 21.
proof. rewrite /replay fold_unit_iter; by cbv delta. qed.
lemma replay22 ['s] (step : 's -> 's) (s : 's) : iter 22 step s = replay step s 22.
proof. rewrite /replay fold_unit_iter; by cbv delta. qed.
lemma replay23 ['s] (step : 's -> 's) (s : 's) : iter 23 step s = replay step s 23.
proof. rewrite /replay fold_unit_iter; by cbv delta. qed.

lemma real_before_halt :
  (real_example 21).`4 = None /\ (real_example 21).`3 = (EnvActor,WireReply decided_42).
proof.
rewrite /real_example /real_context_run.
rewrite !replay21.
by cbv delta.
qed.

lemma ideal_before_halt :
  (ideal_example 21).`4 = None /\ (ideal_example 21).`3 = (EnvActor,WireReply decided_42).
proof.
rewrite /ideal_example /ideal_context_run.
rewrite !replay21.
by cbv delta.
qed.

lemma real_external_context :
  (real_example 22).`4 = Some true /\ (real_example 22).`1.`1.`1 = 1 /\
  (real_example 22).`2.`3 7 = 110 /\ (real_example 22).`2.`3 8 = 191 /\
  (real_example 22).`2.`3 9 = 90 /\ (real_example 22).`2.`2 = 11.
proof.
rewrite /real_example /real_context_run.
rewrite !replay22.
by cbv delta.
qed.

lemma ideal_external_context :
  (ideal_example 22).`4 = Some true /\ (ideal_example 22).`1.`1.`1 = 1 /\
  (ideal_example 22).`2.`3 7 = 110 /\ (ideal_example 22).`2.`3 8 = 191 /\
  (ideal_example 22).`2.`3 9 = 90 /\ unpack_adv (ideal_example 22).`2.`2 = 11.
proof.
rewrite /ideal_example /ideal_context_run.
rewrite !replay22.
by cbv delta.
qed.

lemma real_halt_is_sticky : (real_example 23).`4 = Some true.
proof.
rewrite /real_example /real_context_run.
rewrite !replay23.
by cbv delta.
qed.

lemma ideal_halt_is_sticky : (ideal_example 23).`4 = Some true.
proof.
rewrite /ideal_example /ideal_context_run.
rewrite !replay23.
by cbv delta.
qed.

lemma example_projection_count :
  size (context_wire_trace addressed_real example_z example_a example_x
    (context_initial example_initial) (take 22 activation_tokens)) = 16 /\
  size (context_wire_trace addressed_ideal example_z (simulate_adv example_a) example_x
    (context_initial (relay_initial example_initial)) (take 22 activation_tokens)) = 16.
proof. by cbv delta. qed.
