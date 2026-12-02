ec_requires +Int +List +SingleRound +RoundSimulation.

direct ClientPort {
  in client@start(ids : int list, weights : (int * int) list, bad : int list, leader : int, candidate : int)
  out decide(node : int, block : int)@client
}
direct Client { D : ClientPort }

adversarial SchedulerPort {
  in schedule(command : request)
  out notify(observation : notice)
}
adversarial Scheduler { A : SchedulerPort }

adversarial IdealControl {
  in enact(command : request)
  out observe(observation : notice)
}

(* The two machines call separately defined transitions from RoundSimulation.ec.
   The activation uses the scheduler's node and action code. The remaining tuple
   fields are ignored on this path. *)
functionality RealRound implements Client Scheduler {
  party Validators serves Client.D Scheduler.A {
    initial state Init {
      match message with
      | client@Client.D.start(ids,weights,bad,leader,candidate) => {
          if (configured ids weights bad leader) {
            send Scheduler.A.notify(receipt (ids,weights,bad,leader,candidate))
              and transition Running(client,(ids,weights,bad,leader,candidate),real_initial).
          } else { fail. }
        }
      end
    }

    state Running(client : port, cfg : config, st : real_state) {
      var e : event;
      var accepted : bool;
      var result : real_state * notice;
      var observation : notice;
      match message with
      | Scheduler.A.schedule(command) => {
          e <- event_for cfg st.`1 command;
          accepted <- real_allowed cfg st e;
          result <- real_finish st e accepted;
          observation <- result.`2;
          if (observation.`1 = 3) {
            send Client.D.decide(observation.`2,observation.`4)@client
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

functionality IdealRound implements Client IdealControl {
  initial state Init {
    match message with
    | client@Client.D.start(ids,weights,bad,leader,candidate) => {
        if (configured ids weights bad leader) {
          send IdealControl.observe(receipt (ids,weights,bad,leader,candidate))
            and transition Running(client,(ids,weights,bad,leader,candidate),empty_history).
        } else { fail. }
      }
    end
  }

  state Running(client : port, cfg : config, st : history) {
    var e : event;
    var accepted : bool;
    var result : history * notice;
    var observation : notice;
    match message with
    | IdealControl.enact(command) => {
        e <- event_for cfg st command;
        accepted <- ideal_allowed cfg st e;
        result <- ideal_finish st e accepted;
        observation <- result.`2;
        if (observation.`1 = 3) {
          send Client.D.decide(observation.`2,observation.`4)@client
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
simulator RoundSimulator uses IdealControl simulates RealRound {
  initial state Init {
    match message with
    | IdealControl.observe(observation) => {
        send RealRound.Scheduler.A.notify(simulator_notice observation)
          and transition Relaying.
      }
    end
  }

  state Relaying {
    match message with
    | RealRound.Scheduler.A.schedule(command) => {
        send IdealControl.enact(simulator_command command)
          and transition Relaying.
      }
    | IdealControl.observe(observation) => {
        send RealRound.Scheduler.A.notify(simulator_notice observation)
          and transition Relaying.
      }
    end
  }
}
