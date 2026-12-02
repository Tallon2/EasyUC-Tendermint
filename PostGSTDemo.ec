require import AllCore Int List.
require import MultiRound MultiRoundSimulation SharedClock AddressedGExec
  PaperInterfaces PaperInterfaceDemo PostGSTLiveness TimedDecisionTrace.

op demo_timeouts = linear_timeouts 15 2 7 1 8 1.
op paper_bound p d r t horizon =
  t + failed_prefix (fail_cost p d) r horizon + success_cost p d (r+horizon).

lemma round_budget_example :
  fail_cost demo_timeouts 2 3 = 58 /\ fail_cost demo_timeouts 2 4 = 63 /\
  paper_bound demo_timeouts 2 3 10 2 = 151.
proof.
rewrite /paper_bound.
have two : 2 = 1+1 by done.
have one : 1 = 0+1 by done.
have nonnegative1 : 0 <= 1 by done.
have nonnegative0 : 0 <= 0 by done.
have p2 := failed_prefix_next (fail_cost demo_timeouts 2) 3 1 nonnegative1.
have p1 := failed_prefix_next (fail_cost demo_timeouts 2) 3 0 nonnegative0.
by rewrite -two in p2; rewrite -one in p1; rewrite p2 p1 failed_prefix0; cbv delta.
qed.

lemma empty_failure_window :
  paper_bound demo_timeouts 2 3 10 0 = 28.
proof. rewrite /paper_bound failed_prefix0; by cbv delta. qed.

(* A three-validator roster with weights 5, 1, 1 gives validator 0
   enough voting weight for the example certificate. All are honest. *)
op example_members : application_config = ([0;1;2],[(0,5);(1,1);(2,1)],[]).
op example_open = Environment (OpenPolicy 10 9 example_members demo_policy).
op first_decision_requests = [
  example_open;Environment port_submit;tick;
  pulse 0;deliver 0 0;pulse 0;deliver 0 3;pulse 0;deliver 0 6;pulse 0
].
op certificate_delivered = first_decision_requests ++
  [deliver 1 1;deliver 1 4;deliver 1 7;deliver 2 2;deliver 2 5;deliver 2 8;tick].
op missing_activation = certificate_delivered ++ [pulse 1].
op immediate_activations = missing_activation ++ [pulse 2].
op sample_decisions = [(1,10,9,0,0,42);(2,10,9,1,0,42);(2,10,9,2,0,42)].

op example_proposal : packet = (0,0,0,42,-1).
op example_prevote : packet = (0,0,1,42,-1).
op example_precommit : packet = (0,0,2,42,-1).
op receipt_for p (m : packet) : service_mark = (1,10,9,p,m,true).
op offer (m : packet) : service_mark = (1,10,9,m.`1,m,false).
op example_packages = [example_proposal;example_prevote;example_precommit].
op observed_service =
  [offer example_proposal;receipt_for 0 example_proposal;
   offer example_prevote;receipt_for 0 example_prevote;
   offer example_precommit;receipt_for 0 example_precommit] ++
  map (receipt_for 1) example_packages ++ map (receipt_for 2) example_packages.

lemma sample_service_is_observed :
  service_trace addressed_ideal addressed_empty missing_activation = observed_service.
proof. by cbv delta. qed.

lemma gossip_needs_activation :
  gossip_prefix demo_honest 0 1 2 (service_trace addressed_ideal addressed_empty missing_activation) /\
  !all_decided_by [0;1;2] 10 9 (decision_trace addressed_ideal addressed_empty missing_activation) 2.
proof. rewrite sample_service_is_observed; by cbv delta. qed.

lemma decisions_meet_deadline_in_both_worlds :
  decision_trace addressed_real addressed_empty immediate_activations = sample_decisions /\
  decision_trace addressed_ideal addressed_empty immediate_activations = sample_decisions /\
  !all_decided_by [0;1;2] 10 9 sample_decisions 1 /\ all_decided_by [0;1;2] 10 9 sample_decisions 2.
proof. by cbv delta. qed.
