require import AllCore Int List BitEncoding Distr UCBasicTypes.
require import MultiRound MultiRoundSimulation SharedClock AddressedGExec ContextGExec
               GUCExecutionBridge GUCBridgeDemo SimulatorCost ResourceCost PPTGExec.

(* The fixture serializes its small words into octets. This codec is scoped
   to the messages in the fixture; the general proof takes a width bound. *)
op octet n = BS2Int.int2bs 8 (n + 128).
op packet_frame (p : packet) =
  octet p.`1 ++ octet p.`2 ++ octet p.`3 ++ octet p.`4 ++ octet p.`5.
op envelope_frame (e : envelope) =
  octet e.`1.`1 ++ octet e.`1.`2 ++ octet e.`1.`3 ++ octet e.`2.`1 ++ packet_frame e.`2.`2.
op receipt_frame (s : shared_notice) =
  with s = CandidateReceipt sid h p k => octet 1 ++ octet sid ++ octet h ++ octet p ++ octet k
  with s = _ => [].
op notice_frame (n : address_notice) =
  with n = Wrapped s => receipt_frame s
  with n = Announced rows => octet 2 ++ octet (size rows) ++ flatten (map envelope_frame rows)
  with n = _ => [].
op fixture_input_frame (msg : int signal) =
  with msg = FromAux sid value => octet 3 ++ octet sid ++ octet value
  with msg = WireReply n => notice_frame n
  with msg = _ => [].
op fixture_output_frame (cmd : int adv_action) =
  with cmd = AdvToEnv n => octet 4 ++ octet n
  with cmd = AdvWire req => if req = Activate 10 (Pulse 0) then octet 5 ++ octet 10 ++ octet 0 else []
  with cmd = _ => [].
op input_bits (msg : int signal) = size (fixture_input_frame msg).
op output_bits (cmd : int adv_action) = size (fixture_output_frame cmd).
op fixture_adversary (pc : int) (msg : int signal) = (bridge_a pc msg,3 + 2*pc).
op fixture_bill = costed_sample bootstrap (fun (_ : unit) => initial_machines)
  bridge_z fixture_adversary bridge_x input_bits output_bits twelve ().

lemma fixture_ledger :
  fixture_bill = (Some true,[(3,40,16);(5,24,24);(7,304,16)]).
proof. cbv delta. by rewrite !size_cat !size_map !size_iota. qed.

lemma fixture_total :
  total_a_work fixture_bill.`2 = 15 /\
  total_overhead fixture_bill.`2 = 448 /\
  relay_bill fixture_bill.`2 = 463.
proof. by rewrite fixture_ledger; cbv delta. qed.

lemma fixed_frame_copy_work (bits : bool list) :
  (counted_append bits []).`2 = size bits.
proof. by rewrite append_charges_old_prefix. qed.
