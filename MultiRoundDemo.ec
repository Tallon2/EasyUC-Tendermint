require import AllCore List Int MultiRound MultiRoundSimulation.

(* A concrete cross-round scenario. The expectations are explicit rather
   than derived from the notification functions under test. *)
op demo_config : mr_config = legacy_config [0;3;1;2] [(0,5);(3,2);(1,1);(2,1)] [3] 42.
op deliver_ok : multi_notice = (2,0,0,0,0,0).
op rejected : multi_notice = (0,0,0,0,0,0).

op commands : (multi_command * multi_notice) list = [
  (Propose 0 0, (1,0,0,0,42,-1));
  (Deliver 0 (0,0,0,42,-1), deliver_ok);
  (Deliver 1 (0,0,0,42,-1), deliver_ok);
  (Prevote 0 0 42, (1,0,0,1,42,-1));
  (Inject (3,0,1,42,-1), (1,3,0,1,42,-1));
  (Deliver 0 (0,0,1,42,-1), deliver_ok);
  (Deliver 0 (3,0,1,42,-1), deliver_ok);
  (ObservePoLC 0 0 42, (6,0,0,0,42,0));
  (Precommit 0 0 42, (1,0,0,2,42,-1));
  (Inject (3,0,2,42,-1), (1,3,0,2,42,-1));
  (Deliver 0 (0,0,2,42,-1), deliver_ok);
  (Deliver 0 (3,0,2,42,-1), deliver_ok);
  (Advance 0 1, (5,0,1,0,0,0));
  (Inject (3,1,0,99,-1), (1,3,1,0,99,-1));
  (Deliver 0 (3,1,0,99,-1), deliver_ok);
  (Prevote 0 1 99, rejected);
  (Inject (3,1,0,99,0), (1,3,1,0,99,0));
  (Deliver 0 (3,1,0,99,0), deliver_ok);
  (Prevote 0 1 99, rejected);
  (Prevote 0 1 (-1), (1,0,1,1,-1,-1));
  (Deliver 1 (0,1,1,-1,-1), deliver_ok);
  (Advance 1 1, (5,1,1,0,0,0));
  (Inject (3,1,0,42,0), (1,3,1,0,42,0));
  (Deliver 1 (3,1,0,42,0), deliver_ok);
  (Prevote 1 1 42, rejected);
  (Deliver 1 (0,0,1,42,-1), deliver_ok);
  (Deliver 1 (3,0,1,42,-1), deliver_ok);
  (Prevote 1 1 42, (1,1,1,1,42,-1));
  (Inject (3,1,1,99,-1), (1,3,1,1,99,-1));
  (Deliver 0 (0,1,1,-1,-1), deliver_ok);
  (Deliver 0 (3,1,1,99,-1), deliver_ok);
  (Precommit 0 1 (-1), (1,0,1,2,-1,-1));
  (Inject (3,1,2,99,-1), (1,3,1,2,99,-1));
  (Deliver 0 (0,1,2,-1,-1), deliver_ok);
  (Deliver 0 (3,1,2,99,-1), deliver_ok);
  (Advance 0 2, (5,0,2,0,0,0));
  (TryDecide 0 0 42, (3,0,0,0,42,0));
  (TryDecide 0 0 42, rejected)
].

op scripted_check ['s] (machine : 's -> multi_command -> 's * multi_notice)
    (s : 's) (script : (multi_command * multi_notice) list) : bool =
  with script = [] => true
  with script = action :: rest =>
    let out = machine s action.`1 in
    out.`2 = action.`2 /\ scripted_check machine out.`1 rest.

lemma demo_config_valid : well_configured demo_config.
proof. by cbv delta. qed.

lemma real_demo : scripted_check (multi_real_next demo_config) multi_initial commands.
proof. by cbv delta. qed.

lemma ideal_demo : scripted_check (multi_ideal_next demo_config) [] commands.
proof. by cbv delta. qed.
