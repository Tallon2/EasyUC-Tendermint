ec_requires +Int +List +MultiRound +MultiRoundSimulation MultiRoundRoute.

direct ClientPort {
  in client@start(ids : int list, weights : (int * int) list, bad : int list, candidate : int)
  out decide(node : int, round : int, block : int)@client
}
direct Client { D : ClientPort }

adversarial SchedulerPort {
  in schedule(command : multi_command)
  out notify(observation : multi_notice)
}
adversarial Scheduler { A : SchedulerPort }

adversarial IdealControl {
  in enact(command : multi_command)
  out observe(observation : multi_notice)
}

(* The machines use the proved transitions in MultiRoundSimulation.ec. *)
functionality RealMultiRound implements Client Scheduler {
  party Validators serves Client.D Scheduler.A {
    initial state Init {
      match message with
      | client@Client.D.start(ids,weights,bad,candidate) => {
          if (well_configured (legacy_config ids weights bad candidate)) {
            send Scheduler.A.notify(multi_ready)
              and transition Running(client,(legacy_config ids weights bad candidate),multi_initial).
          } else { fail. }
        }
      end
    }

    state Running(client : port, cfg : mr_config, st : multi_real_state) {
      var result : multi_real_state * multi_notice;
      var observation : multi_notice;
      match message with
      | Scheduler.A.schedule(command) => {
          result <- multi_real_next cfg st command;
          observation <- result.`2;
          if (observation.`1 = 3) {
            send Client.D.decide(observation.`2,observation.`3,observation.`5)@client
              and transition Running(client,cfg,result.`1).
          } else {
            send Scheduler.A.notify(observation)
              and transition Running(client,cfg,result.`1).
          }
        }
      | * => { fail. }
      end
    }
  }
}

functionality IdealMultiRound implements Client IdealControl {
  initial state Init {
    match message with
    | client@Client.D.start(ids,weights,bad,candidate) => {
        if (well_configured (legacy_config ids weights bad candidate)) {
          send IdealControl.observe(multi_ready)
            and transition Running(client,(legacy_config ids weights bad candidate),[]).
        } else { fail. }
      }
    end
  }

  state Running(client : port, cfg : mr_config, st : mr_history) {
    var result : mr_history * multi_notice;
    var observation : multi_notice;
    match message with
    | IdealControl.enact(command) => {
        result <- multi_ideal_step cfg st command;
        observation <- result.`2;
        if (observation.`1 = 3) {
          send Client.D.decide(observation.`2,observation.`3,observation.`5)@client
            and transition Running(client,cfg,result.`1).
        } else {
          send IdealControl.observe(observation)
            and transition Running(client,cfg,result.`1).
        }
      }
    | * => { fail. }
    end
  }
}

(* Only the functionality's public notices cross the ideal control interface.
   Honest decisions are sent directly to the client by the functionality. *)
simulator MultiRoundSimulator uses IdealControl simulates RealMultiRound {
  initial state Init {
    match message with
    | IdealControl.observe(observation) => {
        send RealMultiRound.Scheduler.A.notify(relay_notice observation)
          and transition Relaying.
      }
    end
  }

  state Relaying {
    match message with
    | RealMultiRound.Scheduler.A.schedule(command) => {
        send IdealControl.enact(relay_command command)
          and transition Relaying.
      }
    | IdealControl.observe(observation) => {
        send RealMultiRound.Scheduler.A.notify(relay_notice observation)
          and transition Relaying.
      }
    end
  }
}
