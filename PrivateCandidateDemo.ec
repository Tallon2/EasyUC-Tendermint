require import AllCore Int List MultiRound MultiRoundSimulation SharedClock AddressedGExec ContextGExec.
require ContextDemo.

op private_config : application_config = ([0;3;1;2],[(0,5);(3,2);(1,1);(2,1)],[3]).
op receipt (k : int) = WireReply<:int> (Wrapped (CandidateReceipt 10 9 0 k)).

op candidate_z (s : int * int) (msg : int signal) : (int * int) * int env_action =
  let (phase,secret) = s in
  if phase = 0 /\ msg = Boot then
    ((1,secret),EnvWire (OpenApplication 10 9 private_config))
  else if phase = 1 /\ msg = WireReply (Wrapped (SessionReady 10)) then
    ((2,secret),EnvWire (SubmitAt 10 99 0 secret))
  else if phase = 2 /\ msg = WireReply Denied then
    ((3,secret),EnvWire (SubmitAt 10 9 3 secret))
  else if phase = 3 /\ msg = WireReply (Wrapped Refused) then
    ((4,secret),EnvWire (SubmitAt 10 9 0 (-8)))
  else if phase = 4 /\ msg = AdvYield then
    ((5,secret),EnvWire (SubmitAt 10 9 0 secret))
  else if phase = 5 /\ msg = AdvYield then
    ((6,secret),EnvWire (SubmitAt 10 9 0 97))
  else (s,Halt (phase = 6 /\ msg = FromAdv secret)).

op relay_published (s : int) (n : address_notice) : int * int adv_action =
  with n = Announced es =>
    if s = 3 then (4,AdvToEnv (nth ContextDemo.no_envelope es 0).`2.`2.`4) else (s,Yield)
  with n = _ => (s,Yield).

op candidate_a (s : int) (msg : int signal) : int * int adv_action =
  with msg = WireReply n =>
    if s = 0 /\ msg = receipt 0 then (1,Yield)
    else if s = 1 /\ msg = receipt 1 then (2,Yield)
    else if s = 2 /\ msg = receipt 2 then (3,AdvWire (Activate 10 (Drive (Propose 0 0))))
    else relay_published s n
  with msg = _ => (s,Yield).

op candidate_x (_ s : int) (_ : int signal) : int * int aux_action = (s,AuxToEnv 0).
op inputs (v : int) = ((0,v),0,fun (_ : int) => 0).
op real_candidate v n = real_context_run candidate_z candidate_a candidate_x (inputs v) n.
op ideal_candidate v n = ideal_context_run candidate_z candidate_a candidate_x (inputs v) n.

lemma replay8 ['s] (step : 's -> 's) (s : 's) : iter 8 step s = ContextDemo.replay step s 8.
proof. rewrite /ContextDemo.replay ContextDemo.fold_unit_iter; by cbv delta. qed.
lemma replay9 ['s] (step : 's -> 's) (s : 's) : iter 9 step s = ContextDemo.replay step s 9.
proof. rewrite /ContextDemo.replay ContextDemo.fold_unit_iter; by cbv delta. qed.
lemma replay11 ['s] (step : 's -> 's) (s : 's) : iter 11 step s = ContextDemo.replay step s 11.
proof. rewrite /ContextDemo.replay ContextDemo.fold_unit_iter; by cbv delta. qed.

lemma real_before_publication :
  (real_candidate 42 8).`3 = (AdvActor,receipt 2) /\
  (real_candidate 99 8).`3 = (AdvActor,receipt 2) /\
  (oget ((real_candidate 42 8).`1.`2 10)).`3 = [] /\
  (oget ((real_candidate 99 8).`1.`2 10)).`3 = [] /\
  (oget ((real_candidate 42 8).`1.`1.`2 10)).`2.`2 = [] /\
  (oget ((real_candidate 99 8).`1.`1.`2 10)).`2.`2 = [].
proof. rewrite /real_candidate /real_context_run !replay8; by cbv delta. qed.

lemma ideal_before_publication :
  (ideal_candidate 42 8).`3 = (AdvActor,receipt 2) /\
  (ideal_candidate 99 8).`3 = (AdvActor,receipt 2) /\
  candidate_queue (legacy_config private_config.`1 private_config.`2 private_config.`3 nil_value) (oget ((ideal_candidate 42 8).`1.`1.`2 10)).`2 0 = [-8;42;97] /\
  candidate_queue (legacy_config private_config.`1 private_config.`2 private_config.`3 nil_value) (oget ((ideal_candidate 99 8).`1.`1.`2 10)).`2 0 = [-8;99;97].
proof. rewrite /ideal_candidate /ideal_context_run !replay8; by cbv delta. qed.

lemma real_publication :
  (real_candidate 42 9).`3 = (AdvActor,WireReply (ContextDemo.publish_example 0 (0,0,0,42,-1))) /\
  (real_candidate 99 9).`3 = (AdvActor,WireReply (ContextDemo.publish_example 0 (0,0,0,99,-1))).
proof. rewrite /real_candidate /real_context_run !replay9; by cbv delta. qed.

lemma ideal_publication :
  (ideal_candidate 42 9).`3 = (AdvActor,WireReply (ContextDemo.publish_example 0 (0,0,0,42,-1))) /\
  (ideal_candidate 99 9).`3 = (AdvActor,WireReply (ContextDemo.publish_example 0 (0,0,0,99,-1))) /\
  candidate_queue (legacy_config private_config.`1 private_config.`2 private_config.`3 nil_value) (oget ((ideal_candidate 42 9).`1.`1.`2 10)).`2 0 = [97] /\
  candidate_queue (legacy_config private_config.`1 private_config.`2 private_config.`3 nil_value) (oget ((ideal_candidate 99 9).`1.`1.`2 10)).`2 0 = [97].
proof. rewrite /ideal_candidate /ideal_context_run !replay9; by cbv delta. qed.

lemma both_worlds_return_published_value :
  (real_candidate 42 11).`4 = Some true /\ (ideal_candidate 42 11).`4 = Some true /\
  (real_candidate 99 11).`4 = Some true /\ (ideal_candidate 99 11).`4 = Some true.
proof.
rewrite /real_candidate /ideal_candidate /real_context_run /ideal_context_run !replay11.
by cbv delta.
qed.
