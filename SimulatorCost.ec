require import AllCore Int List Distr StdOrder StdRing.
require import MultiRound MultiRoundSimulation SharedClock AddressedGExec ContextGExec.

(* A supplies its next state and action together with the cost of that
   activation. The meter is ghost state and is never delivered to a machine. *)
type ('m,'a) priced_adversary = 'a -> 'm signal -> ('a * 'm adv_action) * int.
type relay_sample = int * int * int.  (* A work, input bits, output bits *)

op erase_price ['m 'a] (a : ('m,'a) priced_adversary) : ('m,'a) adv_reaction =
  fun state signal => (a state signal).`1.

op price_relay ['m 'a] (a : ('m,'a) priced_adversary)
    (input_bits : 'm signal -> int) (output_bits : 'm adv_action -> int)
    (state : 'a relay_state) (signal : 'm signal)
    : ('a relay_state * 'm adv_action) * relay_sample =
  let result = a (unpack_adv state) signal in
  ((WrappedAdv result.`1.`1,result.`1.`2),
   (result.`2,input_bits signal,output_bits result.`1.`2)).

lemma price_relay_erases ['m 'a] (a : ('m,'a) priced_adversary) input_bits output_bits state signal :
  (price_relay a input_bits output_bits state signal).`1 = simulate_adv (erase_price a) state signal.
proof. done. qed.

op relay_turn ['m 'z 'a 'x] (z : ('m,'z) env_reaction) (a : ('m,'a) priced_adversary)
    (x : ('m,'x) aux_reaction) input_bits output_bits
    (s : (mr_history,'z,'a relay_state,'x,'m) context_state)
    : (mr_history,'z,'a relay_state,'x,'m) context_state * relay_sample option =
  if s.`4 = None /\ s.`3.`1 = AdvActor then
    let priced = price_relay a input_bits output_bits s.`2.`2 s.`3.`2 in
    let next = priced.`1 in
    let updated = (s.`1,(s.`2.`1,next.`1,s.`2.`3),s.`3,s.`4) in
    (run_adv addressed_ideal updated next.`2,Some priced.`2)
  else (context_step addressed_ideal z (simulate_adv (erase_price a)) x s,None).

lemma relay_turn_erases ['m 'z 'a 'x] (z : ('m,'z) env_reaction) (a : ('m,'a) priced_adversary)
    (x : ('m,'x) aux_reaction) input_bits output_bits (s : (mr_history,'z,'a relay_state,'x,'m) context_state) :
  (relay_turn z a x input_bits output_bits s).`1 =
  context_step addressed_ideal z (simulate_adv (erase_price a)) x s.
proof.
rewrite /relay_turn.
case (s.`4 = None /\ s.`3.`1 = AdvActor) => //= -[active turn].
rewrite price_relay_erases /context_step active /= turn.
rewrite /=.
by rewrite /for_adv active.
qed.

op relay_execution ['m 'z 'a 'x] (z : ('m,'z) env_reaction) (a : ('m,'a) priced_adversary)
    (x : ('m,'x) aux_reaction) input_bits output_bits
    (s : (mr_history,'z,'a relay_state,'x,'m) context_state) (steps : unit list)
    : (mr_history,'z,'a relay_state,'x,'m) context_state * relay_sample list =
  with steps = [] => (s,[])
  with steps = _ :: rest =>
    let current = relay_turn z a x input_bits output_bits s in
    let later = relay_execution z a x input_bits output_bits current.`1 rest in
    (later.`1,if current.`2 = None then later.`2 else oget current.`2 :: later.`2).

lemma relay_execution_erases ['m 'z 'a 'x] (z : ('m,'z) env_reaction)
    (a : ('m,'a) priced_adversary) (x : ('m,'x) aux_reaction) input_bits output_bits
    (s : (mr_history,'z,'a relay_state,'x,'m) context_state) steps :
  (relay_execution z a x input_bits output_bits s steps).`1 =
  iter (size steps) (context_step addressed_ideal z (simulate_adv (erase_price a)) x) s.
proof.
elim: steps s => [|_ rest ih] s /=; first by rewrite iter0.
by rewrite ih relay_turn_erases addzC iterSr // size_ge0.
qed.

lemma relay_activations_within_budget ['m 'z 'a 'x] (z : ('m,'z) env_reaction)
    (a : ('m,'a) priced_adversary) (x : ('m,'x) aux_reaction) input_bits output_bits
    (s : (mr_history,'z,'a relay_state,'x,'m) context_state) steps :
  size (relay_execution z a x input_bits output_bits s steps).`2 <= size steps.
proof.
elim: steps s => [|_ rest ih] s //=.
case ((relay_turn z a x input_bits output_bits s).`2 = None) => /= no_charge.
- apply (lez_trans (size rest)); first exact (ih _).
  by rewrite lez_addr.
by rewrite lez_add2l; apply ih.
qed.

(* Binary frame forwarding uses two bit-by-bit copies and a fixed tag
   dispatch charge. The private A state stays in place between calls. *)
op relay_overhead (sample : relay_sample) = 8 + sample.`2 + sample.`3.
op total_a_work (samples : relay_sample list) = foldr (fun (s : relay_sample) sum => s.`1 + sum) 0 samples.
op total_overhead (samples : relay_sample list) = foldr (fun s sum => relay_overhead s + sum) 0 samples.
op relay_bill samples = total_a_work samples + total_overhead samples.
op frame_within bits (sample : relay_sample) =
  0 <= sample.`2 /\ sample.`2 <= bits /\ 0 <= sample.`3 /\ sample.`3 <= bits.

lemma relay_overhead_bound bits (samples : relay_sample list) :
  all (frame_within bits) samples =>
  total_overhead samples <= size samples * (8 + bits + bits).
proof.
elim: samples => [|[work read write] rest ih] //=.
move=> [[read0 [readcap [write0 writecap]]] bounded].
rewrite mulzDl mul1z /total_overhead /= -/total_overhead.
apply IntOrder.ler_add; last exact (ih bounded).
rewrite /relay_overhead /=.
apply IntOrder.ler_add=> //.
by rewrite lez_add2l.
qed.

lemma relay_bill_bound bits (samples : relay_sample list) turns :
  0 <= bits => all (frame_within bits) samples => size samples <= turns =>
  relay_bill samples <= total_a_work samples + turns * (8 + bits + bits).
proof.
move=> width frames limit.
rewrite /relay_bill lez_add2l.
apply (lez_trans (size samples * (8 + bits + bits))).
- exact (relay_overhead_bound bits samples frames).
apply IntOrder.ler_wpmul2r=> //.
by apply addz_ge0=> //; apply addz_ge0.
qed.
