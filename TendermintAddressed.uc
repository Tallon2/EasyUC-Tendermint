ec_requires +Int +List +MultiRound +MultiRoundSimulation +SharedClock +AddressedGExec +ContextGExec +AddressedPort +PaperInterfaceDemo AddressedRoute.

direct ClientPort {
  in client@start
  in sender@request(cmd : address_env)
  in sender@bind_owner(target : port, scope : application_port)
  in sender@submit_candidate(sid : int, height : int, value : int)
  out observe(observation : address_notice)@sender
  out owner_bound(scope : application_port)@sender
}
direct Client { D : ClientPort }

adversarial SchedulerPort {
  in schedule(cmd : address_schedule)
  out notify(observation : address_notice)
}
adversarial Scheduler { A : SchedulerPort }

adversarial IdealControl {
  in enact(cmd : address_schedule)
  out report(observation : address_notice)
}

(* The startup notification binds the driver. It is an adapter handshake;
   the abstract experiment begins at the empty global state. *)
functionality RealAddressed implements Client Scheduler {
  party Sessions serves Client.D Scheduler.A {
    initial state Init {
      match message with
      | client@Client.D.start => {
          send Scheduler.A.notify(Wrapped (TimeRead 0))
            and transition Running(client,addressed_empty,[]).
        }
      | * => { fail. }
      end
    }
    state Running(client : port, state_data : multi_real_state addressed_state, owners : bindings) {
      var next : multi_real_state addressed_state * address_notice;
      var registered : bindings option;
      var request : address_env option;
      match message with
      | sender@Client.D.request(cmd) => {
          if (direct_request_allowed client sender cmd) {
            next <- addressed_real state_data (Environment cmd);
            send Client.D.observe(next.`2)@sender
              and transition Running(client,next.`1,owners).
          } else {
            send Client.D.observe(Denied)@sender and transition Running(client,state_data,owners).
          }
        }
      | sender@Client.D.bind_owner(target,scope) => {
          registered <- add_binding owners client sender target scope;
          if (registered = None) {
            send Client.D.observe(Denied)@sender and transition Running(client,state_data,owners).
          } else {
            send Client.D.owner_bound(scope)@sender
              and transition Running(client,state_data,oget registered).
          }
        }
      | sender@Client.D.submit_candidate(sid,height,value) => {
          request <- submit_for owners sender sid height value;
          if (request = None) {
            send Client.D.observe(Denied)@sender and transition Running(client,state_data,owners).
          } else {
            next <- addressed_real state_data (Environment (oget request));
            if (env_reply_actor next.`2 = AdvActor) {
              send Scheduler.A.notify(next.`2) and transition Running(client,next.`1,owners).
            } else {
              send Client.D.observe(next.`2)@sender and transition Running(client,next.`1,owners).
            }
          }
        }
        | Scheduler.A.schedule(cmd) => {
          next <- addressed_real state_data (Schedule cmd);
          if (addressed_decision next.`2) {
            send Client.D.observe(next.`2)@client
              and transition Running(client,next.`1,owners).
          } else {
            send Scheduler.A.notify(next.`2)
              and transition Running(client,next.`1,owners).
          }
        }
      | * => { fail. }
      end
    }
  }
}

functionality IdealAddressed implements Client IdealControl {
  initial state Init {
    match message with
    | client@Client.D.start => {
        send IdealControl.report(Wrapped (TimeRead 0))
          and transition Running(client,addressed_empty,[]).
      }
    | * => { fail. }
    end
  }
  state Running(client : port, state_data : mr_history addressed_state, owners : bindings) {
    var next : mr_history addressed_state * address_notice;
    var registered : bindings option;
    var request : address_env option;
    match message with
    | sender@Client.D.request(cmd) => {
        if (direct_request_allowed client sender cmd) {
          next <- addressed_ideal state_data (Environment cmd);
          send Client.D.observe(next.`2)@sender
            and transition Running(client,next.`1,owners).
        } else {
          send Client.D.observe(Denied)@sender and transition Running(client,state_data,owners).
        }
      }
    | sender@Client.D.bind_owner(target,scope) => {
        registered <- add_binding owners client sender target scope;
        if (registered = None) {
          send Client.D.observe(Denied)@sender and transition Running(client,state_data,owners).
        } else {
          send Client.D.owner_bound(scope)@sender
            and transition Running(client,state_data,oget registered).
        }
      }
    | sender@Client.D.submit_candidate(sid,height,value) => {
        request <- submit_for owners sender sid height value;
        if (request = None) {
          send Client.D.observe(Denied)@sender and transition Running(client,state_data,owners).
        } else {
          next <- addressed_ideal state_data (Environment (oget request));
          if (env_reply_actor next.`2 = AdvActor) {
            send IdealControl.report(next.`2) and transition Running(client,next.`1,owners).
          } else {
            send Client.D.observe(next.`2)@sender and transition Running(client,next.`1,owners).
          }
        }
      }
      | IdealControl.enact(cmd) => {
        next <- addressed_ideal state_data (Schedule cmd);
        if (addressed_decision next.`2) {
          send Client.D.observe(next.`2)@client
            and transition Running(client,next.`1,owners).
        } else {
          send IdealControl.report(next.`2)
            and transition Running(client,next.`1,owners).
        }
      }
    | * => { fail. }
    end
  }
}

simulator AddressSimulator uses IdealControl simulates RealAddressed {
  initial state Init {
    match message with
    | IdealControl.report(observation) => {
        send RealAddressed.Scheduler.A.notify(observation) and transition Relaying.
      }
    end
  }
  state Relaying {
    match message with
    | RealAddressed.Scheduler.A.schedule(cmd) => {
        send IdealControl.enact(cmd) and transition Relaying.
      }
    | IdealControl.report(observation) => {
        send RealAddressed.Scheduler.A.notify(observation) and transition Relaying.
      }
    end
  }
}
