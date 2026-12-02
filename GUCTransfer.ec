require import AllCore Int List Distr UCBasicTypes ContextGExec GUCExecutionBridge MultiRound MultiRoundSimulation AddressedGExec.

(* An external runtime may require different numbers of primitive steps
   between activations. A cut is a state ready for another external turn. *)
op next_cut ['s] (step : 's -> 's) (span : 's -> int) (state : 's) =
  iter (span state) step state.

lemma advance_related_cuts ['s 'r] (step : 's -> 's) span (norm : 'r -> 'r)
    (related : 's -> 'r -> bool) start normal budget :
  0 <= budget => related start normal =>
  (forall s r, related s r => related (next_cut step span s) (norm r)) =>
  related (iter budget (next_cut step span) start) (iter budget norm normal).
proof.
move=> bound first matches.
elim/intind: budget bound => [|n hn ih].
- by rewrite !iter0.
rewrite !iterS //.
exact (matches _ _ ih).
qed.

op observation_prefix ['s 'v] (advance : 's -> 's) (see : 's -> 'v option)
    (state : 's) (budget : unit list) : 'v list =
  with budget = [] => []
  with budget = _ :: tail =>
    let later = observation_prefix advance see (advance state) tail in
    let current = see state in
    if current = None then later else oget current :: later.

lemma cut_refinement_preserves_view ['s 'r 'v] (step : 's -> 's) span (norm : 'r -> 'r)
    (see : 's -> 'v option) (normal_see : 'r -> 'v option)
    (related : 's -> 'r -> bool) start normal budget :
  related start normal =>
  (forall s r, related s r => related (next_cut step span s) (norm r)) =>
  (forall s r, related s r => see s = normal_see r) =>
  observation_prefix (next_cut step span) see start budget =
  observation_prefix norm normal_see normal budget.
proof.
move=> initial relates reflects.
elim: budget start normal initial => [|_ rest ih] //= start normal initial.
by rewrite (reflects start normal initial) (ih _ _ (relates start normal initial)).
qed.

op cut_experiment ['t 's] (coins : 't distr) (initialize : 't -> 's)
    (step : 's -> 's) span (output : 's -> bool option) budget =
  dmap coins (fun tape => output (iter budget (next_cut step span) (initialize tape))).

lemma cut_refinement_preserves_output ['t 's 'r] (coins : 't distr)
    (init : 't -> 's) (normal_init : 't -> 'r) step span norm output normal_output
    (related : 's -> 'r -> bool) budget :
  0 <= budget =>
  (forall tape, related (init tape) (normal_init tape)) =>
  (forall s r, related s r => related (next_cut step span s) (norm r)) =>
  (forall s r, related s r => output s = normal_output r) =>
  cut_experiment coins init step span output budget =
    dmap coins (fun tape => normal_output (iter budget norm (normal_init tape))).
proof.
move=> bound initialize matches project.
rewrite /cut_experiment; apply eq_dmap=> tape.
apply (project _ _).
exact (advance_related_cuts step span norm related _ _ budget bound (initialize tape) matches).
qed.

(* Instantiating this theorem for an independent ITM interpreter requires
   exhibiting the initialized relations, the simulations through its cuts,
   and the output projection of that interpreter in each world. *)
lemma transfer_gexec_to_external_runtime ['t 'm 'z 'a 'x 'r 'i] (auth : port) (coins : 't distr)
    (init : 't -> 'z * 'a * (int -> 'x)) (z : ('m,'z) paper_env) (a : ('m,'a) adv_reaction)
    (x : ('m,'x) aux_reaction) (real_init : 't -> 'r) (ideal_init : 't -> 'i)
    rstep rspan rout istep ispan iout budget :
  0 <= budget =>
  (exists (rel : 'r -> (multi_real_state,'z paper_env_state,'a,'x,'m) routed_state -> bool),
    (forall tape, rel (real_init tape) (Boundary (context_initial (add_empty_bindings (init tape))))) /\
    (forall s r, rel s r =>
      rel (next_cut rstep rspan s) (routed_round addressed_real (compile_environment auth z) a x r)) /\
    (forall s r, rel s r => rout s = routed_output r)) =>
  (exists (rel : 'i -> (mr_history,'z paper_env_state,'a relay_state,'x,'m) routed_state -> bool),
    (forall tape, rel (ideal_init tape) (Boundary (context_initial (relay_initial (add_empty_bindings (init tape)))))) /\
    (forall s r, rel s r =>
      rel (next_cut istep ispan s) (routed_round addressed_ideal (compile_environment auth z) (simulate_adv a) x r)) /\
    (forall s r, rel s r => iout s = routed_output r)) =>
  cut_experiment coins real_init rstep rspan rout budget =
  cut_experiment coins ideal_init istep ispan iout budget.
proof.
move=> bound [real_rel [real_first [real_step real_output]]]
             [ideal_rel [ideal_first [ideal_step ideal_output]]].
rewrite (cut_refinement_preserves_output coins real_init _ rstep rspan _ rout
          routed_output real_rel budget bound real_first real_step real_output).
rewrite (cut_refinement_preserves_output coins ideal_init _ istep ispan _ iout
          routed_output ideal_rel budget bound ideal_first ideal_step ideal_output).
apply: (@eq_trans _ (routed_real_gexec auth coins init z a x budget)).
- rewrite /routed_real_gexec; apply eq_dmap=> tape; by rewrite micro_budget_counts.
apply: (@eq_trans _ (routed_ideal_gexec auth coins init z a x budget)).
- exact (routed_gexec_distribution auth coins init z a x budget bound).
rewrite /routed_ideal_gexec; apply eq_dmap=> tape; by rewrite micro_budget_counts.
qed.
