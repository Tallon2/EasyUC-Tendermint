require import AllCore Int List Distr StdOrder StdRing UCBasicTypes.
require import MultiRound AddressedGExec ContextGExec GUCExecutionBridge SimulatorCost ResourceCost.

(* Finite expressions built out of constants, the security parameter,
   addition and multiplication are polynomials. No clock, policy, or
   adversarial function is evaluated while interpreting the expression. *)
type work_polynomial = [
  Constant of int | SecurityParameter |
  Plus of work_polynomial & work_polynomial |
  Times of work_polynomial & work_polynomial
].

op evaluate_work (p : work_polynomial) (k : int) : int =
  with p = Constant n => n
  with p = SecurityParameter => k
  with p = Plus a b => evaluate_work a k + evaluate_work b k
  with p = Times a b => evaluate_work a k * evaluate_work b k.

op polynomial_bound (f : int -> int) =
  exists p, forall k, 0 <= k => 0 <= f k /\ f k <= evaluate_work p k.

lemma polynomial_constant n :
  0 <= n => polynomial_bound (fun _ => n).
proof. move=> nonnegative; exists (Constant n); by move=> k _. qed.

lemma polynomial_security_parameter : polynomial_bound (fun k => k).
proof. exists SecurityParameter; by move=> k nonnegative. qed.

lemma polynomial_sum (f g : int -> int) :
  polynomial_bound f => polynomial_bound g => polynomial_bound (fun k => f k + g k).
proof.
move=> [p fbound] [q gbound]; exists (Plus p q).
move=> k kn; case: (fbound k kn) => f0 fcap; case: (gbound k kn) => g0 gcap.
split; first exact (addz_ge0 _ _ f0 g0).
exact (IntOrder.ler_add _ _ _ _ fcap gcap).
qed.

lemma polynomial_product (f g : int -> int) :
  polynomial_bound f => polynomial_bound g => polynomial_bound (fun k => f k * g k).
proof.
move=> [p fbound] [q gbound]; exists (Times p q).
move=> k kn; case: (fbound k kn) => f0 fcap; case: (gbound k kn) => g0 gcap.
split; first exact (IntOrder.mulr_ge0 _ _ f0 g0).
exact (IntOrder.ler_pmul _ _ _ _ f0 g0 fcap gcap).
qed.

lemma polynomial_dominated (f g : int -> int) :
  polynomial_bound g => (forall k, 0 <= k => 0 <= f k /\ f k <= g k) =>
  polynomial_bound f.
proof.
move=> [p upper] lower; exists p.
move=> k n; case: (lower k n) => f0 fg; case: (upper k n) => g0 gp.
by split => //; exact (lez_trans (g k) _ _ fg gp).
qed.

op complete_bill turns roster width hook work_a =
  work_a + turns * (8 + width + width) + hybrid_bill turns roster width hook.

lemma complete_bill_polynomial (turns roster width hook work_a : int -> int) :
  polynomial_bound turns => polynomial_bound roster => polynomial_bound width =>
  polynomial_bound hook => polynomial_bound work_a =>
  polynomial_bound (fun k => complete_bill (turns k) (roster k) (width k) (hook k) (work_a k)).
proof.
move=> t v w q a.
have one : polynomial_bound (fun _ => 1) by apply polynomial_constant.
have t1 : polynomial_bound (fun k => 1 + turns k) by apply polynomial_sum.
have v1 : polynomial_bound (fun k => 1 + roster k) by apply polynomial_sum.
have w1 : polynomial_bound (fun k => 1 + width k) by apply polynomial_sum.
have channel : polynomial_bound (fun k => channel_visits (turns k) (roster k)).
- rewrite /channel_visits; apply polynomial_product => //.
  apply polynomial_product => //; by apply polynomial_constant.
have history : polynomial_bound (fun k => history_visits (turns k) (roster k)).
- rewrite /history_visits.
  apply polynomial_product => //; apply polynomial_product => //.
  apply polynomial_product => //; apply polynomial_product => //.
  apply polynomial_product => //; by apply polynomial_constant.
have arithmetic : polynomial_bound (fun k => word_work (width k)).
- rewrite /word_work; by apply polynomial_product.
have resource : polynomial_bound (fun k => hybrid_bill (turns k) (roster k) (width k) (hook k)).
- rewrite /hybrid_bill; apply polynomial_product => //.
  rewrite /hybrid_turn /hook_calls; apply polynomial_sum.
  + apply polynomial_product => //; by apply polynomial_sum.
  by apply polynomial_product.
rewrite /complete_bill; apply polynomial_sum => //.
apply polynomial_sum => //; apply polynomial_product => //.
apply polynomial_sum => //; apply polynomial_sum => //.
by apply polynomial_constant.
qed.

op costed_sample ['t 'm 'z 'a 'x]
    (auth : port) (init : 't -> 'z * 'a * (int -> 'x)) (z : ('m,'z) paper_env)
    (a : ('m,'a) priced_adversary) (x : ('m,'x) aux_reaction) ibits obits steps tape
    : bool option * relay_sample list =
  let start = context_initial (relay_initial (add_empty_bindings (init tape))) in
  let result = relay_execution (compile_environment auth z) a x ibits obits start steps in
  (result.`1.`4,result.`2).

op costed_ideal_gexec ['t 'm 'z 'a 'x]
    (auth : port) (coins : 't distr) (init : 't -> 'z * 'a * (int -> 'x))
    (z : ('m,'z) paper_env) (a : ('m,'a) priced_adversary) (x : ('m,'x) aux_reaction)
    ibits obits steps : (bool option * relay_sample list) distr =
  dmap coins (costed_sample auth init z a x ibits obits steps).

lemma costed_gexec_erases ['t 'm 'z 'a 'x]
    (auth : port) (coins : 't distr) (init : 't -> 'z * 'a * (int -> 'x))
    (z : ('m,'z) paper_env) (a : ('m,'a) priced_adversary) (x : ('m,'x) aux_reaction)
    ibits obits steps :
  dmap (costed_ideal_gexec auth coins init z a x ibits obits steps) fst =
  routed_ideal_gexec auth coins init z (erase_price a) x (size steps).
proof.
rewrite (routed_ideal_projects auth coins init z (erase_price a) x (size steps) (size_ge0 steps)).
rewrite /costed_ideal_gexec dmap_comp /ideal_context_gexec /ideal_context_run.
apply eq_dmap=> tape.
by rewrite /costed_sample /= relay_execution_erases.
qed.

lemma costed_gexec_matches_real ['t 'm 'z 'a 'x]
    (auth : port) (coins : 't distr) (init : 't -> 'z * 'a * (int -> 'x))
    (z : ('m,'z) paper_env) (a : ('m,'a) priced_adversary) (x : ('m,'x) aux_reaction)
    ibits obits steps :
  routed_real_gexec auth coins init z (erase_price a) x (size steps) =
  dmap (costed_ideal_gexec auth coins init z a x ibits obits steps) fst.
proof.
rewrite costed_gexec_erases.
exact (routed_gexec_distribution auth coins init z (erase_price a) x (size steps) (size_ge0 steps)).
qed.

lemma costed_sample_relay_budget ['t 'm 'z 'a 'x]
    (auth : port) (init : 't -> 'z * 'a * (int -> 'x))
    (z : ('m,'z) paper_env) (a : ('m,'a) priced_adversary) (x : ('m,'x) aux_reaction)
    ibits obits steps tape width work_a :
  let bill = (costed_sample auth init z a x ibits obits steps tape).`2 in
  0 <= width => all (frame_within width) bill => total_a_work bill <= work_a =>
  relay_bill bill <= work_a + size steps * (8 + width + width).
proof.
move=> bill w frames cpu.
have turns : size bill <= size steps.
- exact (relay_activations_within_budget (compile_environment auth z) a x ibits obits
    (context_initial (relay_initial (add_empty_bindings (init tape)))) steps).
apply (lez_trans (total_a_work bill + size steps * (8 + width + width))).
- exact (relay_bill_bound width bill (size steps) w frames turns).
by rewrite lez_add2r.
qed.

(* Local resource work can be charged as a separate, verified budget.
   The cost equation for the relay never relies on this optional charge. *)
lemma a_polynomial_execution_family (actual turns roster width hook work_a : int -> int) :
  polynomial_bound turns => polynomial_bound roster => polynomial_bound width =>
  polynomial_bound hook => polynomial_bound work_a =>
  (forall k, 0 <= k => 0 <= actual k /\
    actual k <= complete_bill (turns k) (roster k) (width k) (hook k) (work_a k)) =>
  polynomial_bound actual.
proof.
move=> t v w q a witnessed.
apply (polynomial_dominated actual (fun k => complete_bill (turns k) (roster k) (width k) (hook k) (work_a k))).
- exact (complete_bill_polynomial turns roster width hook work_a t v w q a).
exact witnessed.
qed.

lemma costed_sample_total_budget ['t 'm 'z 'a 'x]
    (auth : port) (init : 't -> 'z * 'a * (int -> 'x))
    (z : ('m,'z) paper_env) (a : ('m,'a) priced_adversary) (x : ('m,'x) aux_reaction)
    ibits obits steps tape width work_a roster hook (resource : resource_sample list) :
  let relay = (costed_sample auth init z a x ibits obits steps tape).`2 in
  0 <= width => 0 <= roster => 0 <= hook =>
  all (frame_within width) relay => total_a_work relay <= work_a =>
  size resource <= size steps => all (resource_within (size steps) roster) resource =>
  relay_bill relay + resource_trace_charge width hook resource <=
  complete_bill (size steps) roster width hook work_a.
proof.
move=> relay w0 v0 q0 frames work len meters.
rewrite /complete_bill.
apply IntOrder.ler_add.
- exact (costed_sample_relay_budget auth init z a x ibits obits steps tape width work_a w0 frames work).
exact (resource_trace_budget (size steps) roster width hook resource (size_ge0 steps) v0 w0 q0 len meters).
qed.

lemma ideal_history_within_activation_budget ['m 'z 'a 'x]
    (z : ('m,'z) env_reaction) (a : ('m,'a) adv_reaction) (x : ('m,'x) aux_reaction)
    (initial : 'z * 'a relay_state * (int -> 'x)) (steps : unit list) :
  let s = context_initial<:mr_history,'z,'a relay_state,'x,'m> initial in
  histories_bounded
    (foldl (fun st _ => context_step addressed_ideal z (simulate_adv a) x st) s steps).`1.`1
    (size steps).
proof.
move=> s; rewrite (context_trace_projects addressed_ideal z (simulate_adv a) x s steps).
pose trace := context_wire_trace addressed_ideal z (simulate_adv a) x s steps.
move=> sid session stored.
apply (lez_trans (size trace)).
- exact (addressed_history_prefix trace sid session stored).
exact (context_wire_count addressed_ideal z (simulate_adv a) x s steps).
qed.

lemma costed_relay_is_polynomial ['t 'm 'z 'a 'x]
    (auth : port) (init : 't -> 'z * 'a * (int -> 'x))
    (z : ('m,'z) paper_env) (a : ('m,'a) priced_adversary) (x : ('m,'x) aux_reaction)
    ibits obits (steps : int -> unit list) (tape : int -> 't) (width work_a : int -> int) :
  polynomial_bound (fun k => size (steps k)) =>
  polynomial_bound width => polynomial_bound work_a =>
  let sample = fun k => (costed_sample auth init z a x ibits obits (steps k) (tape k)).`2 in
  (forall k, 0 <= k => all (frame_within (width k)) (sample k) /\
    0 <= total_a_work (sample k) <= work_a k) =>
  polynomial_bound (fun k => relay_bill (sample k)).
proof.
move=> t w a_bound sample valid.
apply (polynomial_dominated _ (fun k => work_a k + size (steps k) * (8 + width k + width k))).
- apply polynomial_sum => //; apply polynomial_product => //.
  apply polynomial_sum => //; apply polynomial_sum => //; by apply polynomial_constant.
move=> k k0; case: (valid k k0) => frames [work0 workcap].
have overhead0 : forall samples, all (frame_within (width k)) samples => 0 <= total_overhead samples.
- elim=> [|row rest ih] //=.
  move=> [[read0 [_ [write0 _]]] fs].
  rewrite /total_overhead /= -/total_overhead.
  apply addz_ge0; last exact (ih fs).
  rewrite /relay_overhead; apply addz_ge0 => //; by apply addz_ge0.
case: w => p width_cap.
case: (width_cap k k0) => width0 _.
split.
- rewrite /relay_bill; exact (addz_ge0 _ _ work0 (overhead0 _ frames)).
exact (costed_sample_relay_budget auth init z a x ibits obits (steps k) (tape k)
         (width k) (work_a k) width0 frames workcap).
qed.
