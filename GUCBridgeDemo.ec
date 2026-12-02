require import AllCore Int List UCBasicTypes AddressedGExec SharedClock ContextGExec
               GUCExecutionBridge PaperInterfaceDemo MultiRound MultiRoundSimulation.
require ContextDemo.

op bootstrap : port = ([],1).
op proposer_port : port = ([],2).
op unbound_port : port = ([],3).

op bridge_z (pc : int) (msg : int signal) : int * int paper_env_call =
  if pc = 0 /\ msg = Boot then (1,PortRequest bootstrap open_demo_cmd)
  else if pc = 1 /\ msg = WireReply (Wrapped (SessionReady 10)) then
    (2,PortSubmit unbound_port 10 9 42)
  else if pc = 2 /\ msg = WireReply Denied then
    (3,PortBind bootstrap proposer_port (10,9,0))
  else if pc = 3 /\ msg = OwnerBound (10,9,0) then
    (4,PortSubmit proposer_port 10 9 42)
  else if pc = 4 /\ msg = FromAdv 1 then (5,PortRequest bootstrap AdvanceReference)
  else if pc = 5 /\ msg = WireReply (Wrapped (TimeAdvanced 1)) then (6,PaperToAux 7 0)
  else (7,PaperOutput (pc = 6 /\ msg = FromAdv 42)).

op bridge_a (pc : int) (msg : int signal) : int * int adv_action =
  if pc = 0 /\ msg = WireReply (Wrapped (CandidateReceipt 10 9 0 0)) then (1,AdvToEnv 1)
  else if pc = 1 /\ msg = FromAux 7 1 then (2,AdvWire (Activate 10 (Pulse 0)))
  else if pc = 2 /\ msg = WireReply (published 0 (0,0,0,42,-1)) then (3,AdvToEnv 42)
  else (pc,Yield).

op bridge_x (sid pc : int) (msg : int signal) : int * int aux_action =
  if sid = 7 /\ pc = 0 /\ msg = FromEnv 0 then (1,AuxReadClock)
  else if sid = 7 /\ pc = 1 /\ msg = WireReply (Wrapped (TimeRead 1)) then (2,AuxToAdv 1)
  else (pc,AuxToEnv 0).

op compile_z = compile_environment bootstrap bridge_z.
op initial_machines : int * int * (int -> int) = (0,0,fun _ => 0).
op real_start = Boundary (context_initial<:multi_real_state,int paper_env_state,int,int,int>
                           (add_empty_bindings initial_machines)).
op ideal_start = Boundary (context_initial<:mr_history,int paper_env_state,int relay_state,int,int>
                           (relay_initial (add_empty_bindings initial_machines))).
op twelve = [();();();();();();();();();();();()].

op visible_sequence : (actor * int signal) list = [
  (EnvActor,Boot);
  (EnvActor,WireReply (Wrapped (SessionReady 10)));
  (EnvActor,WireReply Denied);
  (EnvActor,OwnerBound (10,9,0));
  (AdvActor,WireReply (Wrapped (CandidateReceipt 10 9 0 0)));
  (EnvActor,FromAdv 1);
  (EnvActor,WireReply (Wrapped (TimeAdvanced 1)));
  (AuxActor 7,FromEnv 0);
  (AuxActor 7,WireReply (Wrapped (TimeRead 1)));
  (AdvActor,FromAux 7 1);
  (AdvActor,WireReply (published 0 (0,0,0,42,-1)));
  (EnvActor,FromAdv 42)
].

lemma real_visible_order :
  routed_view addressed_real compile_z bridge_a bridge_x real_start twelve = visible_sequence.
proof. by cbv delta. qed.

lemma ideal_visible_order :
  routed_view addressed_ideal compile_z (simulate_adv bridge_a) bridge_x ideal_start twelve = visible_sequence.
proof. by cbv delta. qed.

lemma twelve_blocks_output :
  routed_output (iter 36 (micro_step addressed_real compile_z bridge_a bridge_x) real_start) = Some true /\
  routed_output (iter 36 (micro_step addressed_ideal compile_z (simulate_adv bridge_a) bridge_x) ideal_start) = Some true.
proof.
have steps : 36 = 3 * 12 by done.
rewrite steps !micro_budget_counts //.
have count : 12 = size twelve by cbv delta.
rewrite count -!ContextDemo.fold_unit_iter.
by cbv delta.
qed.

(* In the addressed hybrid, a proposer sees its own message after local
   delivery. This isolates an explicit obligation at the Algorithm 1
   interface: its sent log and a scheduled delivery are distinct here. *)
lemma self_delivery_is_explicit :
  observations addressed_real addressed_empty
    [open_demo; Environment port_submit; pulse 0; pulse 0; deliver 0 0; pulse 0] =
  [Wrapped (SessionReady 10);Wrapped (CandidateReceipt 10 9 0 0);
   published 0 (0,0,0,42,-1); notify rejected; delivered; published 4 (0,0,1,42,-1)].
proof. by cbv delta. qed.
