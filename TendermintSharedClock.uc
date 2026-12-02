ec_requires +Int +List +MultiRound +MultiRoundSimulation +SharedClock SharedClockRoute.

direct ClientPort {
  in client@start
  in sender@request(cmd : client_command)
  out observe(observation : shared_notice)@sender
}
direct Client { D : ClientPort }

adversarial SchedulerPort {
  in schedule(cmd : scheduler_command)
  out notify(observation : shared_notice)
}
adversarial Scheduler { A : SchedulerPort }

adversarial IdealControl {
  in enact(cmd : scheduler_command)
  out report(observation : shared_notice)
}

(* The startup notification binds the driver. It is an adapter handshake;
   the abstract experiment begins at the empty global state. *)
functionality RealGlobal implements Client Scheduler {
  party Sessions serves Client.D Scheduler.A {
    initial state Init {
      match message with
      | client@Client.D.start => {
          send Scheduler.A.notify(TimeRead 0)
            and transition Running(client,globals_empty).
        }
      | * => { fail. }
      end
    }
    state Running(client : port, state_data : multi_real_state global_state) {
      var next : multi_real_state global_state * shared_notice;
      match message with
      | sender@Client.D.request(cmd) => {
          next <- shared_real state_data (ClientInput cmd);
          send Client.D.observe(next.`2)@sender
            and transition Running(client,next.`1).
        }
      | Scheduler.A.schedule(cmd) => {
          next <- shared_real state_data (SchedulerInput cmd);
          if (decision_output next.`2) {
            send Client.D.observe(next.`2)@client
              and transition Running(client,next.`1).
          } else {
            send Scheduler.A.notify(next.`2)
              and transition Running(client,next.`1).
          }
        }
      | * => { fail. }
      end
    }
  }
}

functionality IdealGlobal implements Client IdealControl {
  initial state Init {
    match message with
    | client@Client.D.start => {
        send IdealControl.report(TimeRead 0)
          and transition Running(client,globals_empty).
      }
    | * => { fail. }
    end
  }
  state Running(client : port, state_data : mr_history global_state) {
    var next : mr_history global_state * shared_notice;
    match message with
    | sender@Client.D.request(cmd) => {
        next <- shared_ideal state_data (ClientInput cmd);
        send Client.D.observe(next.`2)@sender
          and transition Running(client,next.`1).
      }
    | IdealControl.enact(cmd) => {
        next <- shared_ideal state_data (SchedulerInput cmd);
        if (decision_output next.`2) {
          send Client.D.observe(next.`2)@client
            and transition Running(client,next.`1).
        } else {
          send IdealControl.report(next.`2)
            and transition Running(client,next.`1).
        }
      }
    | * => { fail. }
    end
  }
}

simulator ClockSimulator uses IdealControl simulates RealGlobal {
  initial state Init {
    match message with
    | IdealControl.report(observation) => {
        send RealGlobal.Scheduler.A.notify(observation) and transition Relaying.
      }
    end
  }
  state Relaying {
    match message with
    | RealGlobal.Scheduler.A.schedule(cmd) => {
        send IdealControl.enact(cmd) and transition Relaying.
      }
    | IdealControl.report(observation) => {
        send RealGlobal.Scheduler.A.notify(observation) and transition Relaying.
      }
    end
  }
}
