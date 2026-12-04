# Tendermint Real–Ideal Equivalence Proofs

## Single Round at a Fixed Height

The single-round model builds on weighted quorums and same-round agreement to prove that **real and ideal executions at a fixed height have identical observable traces**. The number of validators, their positive integer voting weights, and the static corruption set are parameters. The total corrupted weight must be strictly below one third of the total voting weight.

## Reproducing the Checks

Build [EasyCrypt](https://github.com/EasyCrypt/easycrypt/tree/761aaf25) and the [EasyUC interpreter (`ucdsl`)](https://github.com/easyuc/EasyUC/tree/97be5322/uc-dsl) at the revisions used for the artifact: EasyCrypt `761aaf25` and EasyUC `97be5322`. Then run the following from the repository root:

```bash
EASYUC_DSL_DIR=/absolute/path/to/EasyUC/uc-dsl bash ./verify.sh
```

The script looks for `easycrypt` on `PATH` by default. It first looks for `ucdsl` under `$EASYUC_DSL_DIR/bin` and then on `PATH`. Use `EASYCRYPT` or `UCDSL` to override either executable path. See [verification.log](verification.log) for the recorded verification results.

## Models and Proofs

| File | Purpose |
| --- | --- |
| [WeightedQuorum.ec](WeightedQuorum.ec) | Weighted quorum intersection, honest overlap, and certificate uniqueness. |
| [SingleRound.ec](SingleRound.ec) | Authenticated delivery, vote deduplication, decision certificates, and same-round agreement. |
| [RoundSimulation.ec](RoundSimulation.ec) | Real and ideal transitions, simulator forwarding, and the observation experiment. |
| [TendermintSimulation.uc](TendermintSimulation.uc) | Connects both transition systems to EasyUC through client, scheduler, ideal control, and simulator interfaces. |
| [simulation-demo.uci](simulation-demo.uci) | Runs the same four-node trace in both worlds and checks notifications and direct decision outputs. |
| [TendermintRound.uc](TendermintRound.uc) and [demo.uci](demo.uci) | Original same-round agreement model and demonstration, also invoked by the verification script. |

At initialization, the honest proposer's client submits a candidate directly. The scheduler receives a receipt containing only the proposer identifier. An activation selects a node and an operation, and the local rules choose the block based on the candidate or the evidence already delivered. A corrupted party can inject records only under its own static identity. Delivery refers to an authenticated published record by the public handle `(origin, phase, block)`. The real execution maintains a separate channel registry. The ideal execution looks up records in the functionality's history and checks a decision for consistency with values already output. The simulator forwards scheduling commands and public notifications. The ideal functionality sends decisions directly to the client.

The proof establishes three results:

1. `channel_matches` shows that both worlds accept the same deliveries whenever the real channel registry is the publication projection of the protocol history.
2. `guard_unreachable` uses weighted same-round agreement to show that the extra ideal guard never blocks a legal real decision. `round_step_equivalence` then shows that the same input produces equal outputs and preserves the relation between successor states.
3. `round_experiment_equivalence` proves trace equality for any nonnegative step budget and any policy that uses the full observable history to choose the next action or stop. Fixing the environment's and adversary's random tapes makes the policy deterministic. With identically distributed tapes, this pointwise result gives the view-distribution equality checked by `round_view_distribution` and implies equal distributions for any distinguishing bit computed from the view.

### Single-Round Demonstration

The paired demonstration uses weights `(5,1,1,2)`, with node 3 corrupted. Both worlds first return a receipt without revealing the candidate. They reject delivery of an unpublished proposal and injection under an honest identity. When activated, the proposer publishes block `42`. Node 0 still cannot decide after receiving the same weight-5 precommit twice. A matching vote that the corrupted party publishes under its own identity brings the total to 7 and lets node 0 decide `42`.

The single-round equivalence theorem concerns an abstract experiment with one session, one candidate, and block votes only. It uses the original voting and decision rules. The EasyUC demonstration checks client ports and message routing. The paper's full `GEXEC` result also needs cross-round locks, `nil`, timeouts, the shared clock, and interleaved external sessions, together with a correspondence between the abstract executor and the paper's GUC semantics.

## Multiple Rounds at a Fixed Height

The multi-round model retains weighted quorums and covers arbitrary rounds and legal event sequences at one height. An honest node's local history records the rounds it entered, votes, authenticated records it received, and valid-value evidence. A non-`nil` precommit represents a local lock on a block. Round changes and `nil` votes preserve existing block locks. Authenticated messages from higher rounds can trigger a round jump. Older proposals and certificates remain available for delayed delivery and decisions.

| File | Purpose |
| --- | --- |
| [MultiRound.ec](MultiRound.ec) | Defines multi-round transitions and proves the lock guard, authenticated evidence properties, and agreement across arbitrary rounds. |
| [MultiRoundSimulation.ec](MultiRoundSimulation.ec) | Relates the channel registry to the ideal history and proves that the extra ideal guard preserves legal decisions and that multi-round views have equal distributions. |
| [TendermintMultiRound.uc](TendermintMultiRound.uc) | Executable interfaces for the real protocol, ideal functionality, and simulator. Client decisions identify the certificate round. |
| [MultiRoundDemo.ec](MultiRoundDemo.ec) | Checks the expected responses to 38 commands per world across rounds 0, 1, and 2. |
| [MultiRoundRoute.ec](MultiRoundRoute.ec) and [multi-round-demo.uci](multi-round-demo.uci) | Concrete trace equations and a script that runs both worlds. EasyCrypt proves these equations from the general transitions, and named history prefixes keep interpreter states compact. |

`lock_requires_earlier_quorum` shows that if an honest node precommits block `v` and later prevotes for a different block `w`, there must have been a prevote quorum for `w` at or after the lock round and strictly before the new prevote round. `commit_blocks_conflicting_prevotes` uses strong induction on the conflicting round. Honest overlap between weighted quorums forces the presumed conflicting certificate to depend on an earlier conflict, which the induction rules out. `cross_round_agreement` uses this result to compare any two decision certificates. `multi_view_distribution` applies it to the ideal decision guard and the two worlds' observation distributions.

In the demonstration, node 0 locks `42` in round 0. In round 1, it rejects `99` and rejects a proposal for `99` with an unsupported claim of a proof of lock change (PoLC) from an earlier round. Another node jumps ahead after receiving higher-round messages and can vote for `42` using the earlier PoLC once the delayed prevote quorum arrives. After a `nil` precommit, node 0 enters round 2 and can still decide `42` using the round-0 certificate. A repeated decision is rejected. The verification script runs the single-round and multi-round checks.

This model proves safety and abstract interaction equivalence at a fixed height. Abstract scheduling triggers round changes and `nil` votes subject to certificate thresholds or higher-round participation thresholds. The detailed timer lifecycle is omitted. Local histories encode state, proposers rotate in configuration order, the candidate is shared and fixed, and blocks are nonnegative integers. The diagnostic interface reports round changes and PoLC recognition. The shared clock, precise scheduling, and interleaved sessions are handled by the models below.

## Shared Reference Clock and Interleaved Sessions

Each world starts with a reference clock at zero. The environment advances it by one using `Tick`, and both the environment and scheduler can read it. Each session maintains its own configuration, consensus history, authenticated channel, and timers. All sessions use the same clock to check deadlines, and opening a session initializes only that session's state. The routing layer binds the session ID to the message reference and checks the original packet against the target session's authenticated records.

| File | Purpose |
| --- | --- |
| [SharedClock.ec](SharedClock.ec) | Clock authorization, timer state, session routing, stepwise coupling, and distribution equality for observable traces and environment output bits. |
| [TendermintSharedClock.uc](TendermintSharedClock.uc) | Direct environment and scheduler interfaces. The ideal simulator forwards scheduler commands and notifications, while direct clock requests and decisions use the client port. |
| [SharedClockDemo.ec](SharedClockDemo.ec) | Checks a 54-command trace spanning two sessions. |
| [SharedClockRoute.ec](SharedClockRoute.ec) and [shared-clock-demo.uci](shared-clock-demo.uci) | Stepwise equations and a script for both worlds. Each equation is derived from the corresponding transition. |

Session-local timers are keyed by `(owner, round, phase)`, with a monotonically increasing generation number within each session. The scheduler can request a timer only when its protocol guard is satisfied, and the model specifies the duration. An early poll returns the remaining time. A stale tag or generation does not trigger a transition. When a matching timer expires, `Wake` maps the proposal, prevote, or precommit timeout to a `nil` prevote, a `nil` precommit, or a regular round advance, respectively. The immediate precommit backed by a `nil` certificate and the round jump backed by sufficient higher-round participation remain available. Voting and round changes clear invalid timers. Advancing the clock alone leaves waiting nodes dependent on scheduler activation.

`shared_step_pair` maintains equal reference times, matching histories and timers in every paired session, and a real registry equal to the publication projection of the corresponding ideal history. It covers environment operations that create sessions, read the clock, or advance it, and scheduler operations that read the clock or run a selected session. Local steps use `multi_step_equivalence`, so the ideal guard still accepts legal real decisions. Induction over a finite number of steps gives observable trace equality. `abstract_gexec_true_probability` gives equal probabilities that the environment outputs 1.

### Correspondence to the Paper's GUC Theorem

| Paper component | Shared-clock model |
| --- | --- |
| Shared \(\mathcal G_{\mathsf{refClock}}\) | The environment port advances the clock in each world. All sessions read the same reference time. |
| Session-local channel and timing resources | The session map routes requests by `sid`. Each session owns its authenticated queues and relative timing state. |
| Forwarding by \(\mathcal S\) | The simulator forwards session scheduling commands and the corresponding observations. Direct environment operations bypass it. |
| \(\mathsf{GEXEC}\) output bit | An adaptive policy with a random tape drives a finite interaction. The environment computes its output bit from the full trace and its private input. |

The checked result is output-distribution equality in this finite interaction semantics. Each session uses a fixed height and candidate configuration. The model uses timer durations of `round + phase + 1` and retains public diagnostics and message handles from the multi-round model. The EasyUC driver also exercises explicit transfers of control and checks routing. General ITM/GUC semantics, concrete message-ID and recipient binding, correspondence for arbitrary external protocols, and PPT costs require further arguments. The proof permits clock progress or scheduling to stop. The conditional termination bound relies on the separate timing argument.

## Authenticated Channel with Message IDs

The shared-clock and interleaved-session model uses a channel adapter with message IDs. Each session fixes its height on creation. When the consensus core accepts a publication, the adapter assigns a separate delivery ID `(sid, height, sequence)` to every configured recipient. The append-only channel table stores the recipient and original packet. To deliver a message, the scheduler supplies the ID. The channel table resolves the payload before passing it to the consensus core.

| File | Purpose |
| --- | --- |
| [AddressedGExec.ec](AddressedGExec.ec) | Authenticated delivery and forwarding, trace projection to the shared-clock core, and addressed environment-output equality. |
| [TendermintAddressed.uc](TendermintAddressed.uc) | Environment and scheduler ports, real and ideal components, and simulator forwarding. |
| [AddressedDemo.ec](AddressedDemo.ec) | Computes the expected responses to 37 public commands in each world. |
| [AddressedRoute.ec](AddressedRoute.ec) and [addressed-demo.uci](addressed-demo.uci) | Stepwise interpreter equations derived from the transitions and a paired interface test. |

`lookup_delivery_sound` checks the session, height, sequence number, recipient, and original record for successful deliveries. `append_keeps_old` preserves existing IDs when broadcast or relay records are appended. `fresh_delivery_resolves` and `attached_number` characterize new IDs. A relay refers to a record already delivered to the forwarder, and its new ID still identifies the original packet. The multi-round model therefore continues to count each original voter once. `addressed_trace_projects` shows that interpreting IDs, removing channel-only actions, and replaying the remaining core commands yields the same final core state.

`addressed_step_pair` uses shared-clock step equivalence and maintains identical public channel tables. In both worlds, the core executes only commands resolved by the channel, and the adapter allocates the same IDs for matching publications. Induction over the interaction length establishes equality of full observation traces. `addressed_gexec_probability` gives equal probabilities of environment output 1. `fanout_cost` bounds the number of records added per broadcast.

The paired demonstration rejects wrong sessions, heights, and recipients, as well as unissued IDs. It shows that valid relays preserve the original voter and that relays and repeated deliveries do not double-count voting weight. Both worlds decide 42 after the second valid sender's vote arrives.

This adapter implements message IDs, recipient binding, and forwarding constraints for the paper's authenticated hybrid model. The proof compares finite interactions. Each session fixes a height and candidate configuration. Broadcasts expand into individual recipient records, and IDs are assigned deterministically. Both worlds use the same public adapter and their respective core transitions. Correspondence to general ITM/GUC semantics and arbitrary external protocols, PPT costs, and termination rely on separate arguments.

## External Machines and Independent Activations

The context execution model represents the environment, scheduler, and external sessions as machines with separate private states and reaction functions. The execution state records the active machine, the message it received, and whether the environment has produced output. One machine runs at a time, then passes control to the appropriate port based on the message type. External sessions can exchange messages by ID, communicate with the environment and scheduler, and read the shared clock. The environment alone can advance the clock. Consensus decisions still go directly to the environment.

| File | Purpose |
| --- | --- |
| [ContextGExec.ec](ContextGExec.ec) | Independent activations, message and permission routing, the relay simulator, context output-distribution equality, and trace projection to the addressed core. |
| [ContextDemo.ec](ContextDemo.ec) | Checks a paired example in which the environment, scheduler, and two external machines interleave. |

Given a scheduler reaction function, `simulate_adv` stores and runs it using a construction independent of the environment, external programs, and random input. `context_step_pair` maintains matching active machines and incoming messages, corresponding machine-private states, and the relation between addressed cores. `context_gexec_distribution` proves equal environment-output distributions for arbitrary initialization tapes, admissible machine reactions, and nonnegative activation budgets. `None` means no output within the budget, while `Some false` records a false output. `context_gexec_true_probability` specializes the result to the probability of `Some true`.

`context_trace_projects` extracts addressed protocol calls from the actual activation sequence. Removing external-only communication and replaying those calls gives the same final protocol state. `context_wire_count` bounds the number of calls by showing that each activation generates at most one. The demonstration runs 22 activations and 16 protocol calls per world. Two external sessions read time 1, leaving the clock unchanged. The environment receives the decision directly and later outputs `true`. At step 21 it has yet to output a bit, which checks that the decision and the environment's output are separate events.

EasyCrypt verifies the external executor. The regression script also checks the addressed EasyUC ports. External machines have private states and interleave through explicit transfers of control. Each consensus session still has a fixed height and candidate configuration. General ITM semantics, the full application input interface, PPT bounds for bit operations, and a timed termination bound require separate arguments.

## Submitting Private Candidates at Runtime

`OpenApplication sid h cfg` takes only the public validator set, weights, and static corruption set. `SubmitAt sid h owner value` lets the environment submit a candidate to a specified honest validator after the session opens. Existing demonstrations can still use `OpenHeight` with a candidate configured at startup.

| File | Purpose |
| --- | --- |
| [MultiRound.ec](MultiRound.ec) | Computes each validator's queue from private inputs and accepted proposal events. Distinguishes authenticated valid-value evidence from pending application inputs. |
| [SharedClock.ec](SharedClock.ec) and [AddressedGExec.ec](AddressedGExec.ec) | Check the session, height, and honest ownership. Assign zero-based receipt indices per validator while preserving the clock, timers, and public channel table. |
| [ContextGExec.ec](ContextGExec.ec) | The environment initiates submissions, and the scheduler receives successful receipts directly. The ideal relay observes only the receipt. The stepwise pairing still applies. |
| [PrivateCandidates.ec](PrivateCandidates.ec) and [PrivateCandidateDemo.ec](PrivateCandidateDemo.ec) | Queue, receipt, and output-distribution lemmas, plus a paired demonstration with two sets of candidate inputs. |

A receipt contains the session, height, validator identifier, and input index. The model does not check candidate validity on submission. A proposer prefers existing valid-value evidence and otherwise chooses the first nonnegative candidate in submission order. Publishing a new proposal removes the selected candidate and any preceding invalid inputs from the queue. Re-proposing from existing evidence leaves the queue unchanged. The scheduler can request proposer activation. The public channel exposes the candidate only when the proposal is published.

`receipt_hides_value` and `real_receipt_hides_value` compare receipts from the same submission port for different candidate values. `private_input_gexec` proves output-distribution equality for a finite activation budget with arbitrary environment reactions that can submit candidates, scheduler reactions, external sessions, and joint random initialization. The demonstrations use 42 and 99 as private inputs. In both cases, the first eight activations expose receipts only and leave the public channel empty. The ninth activation reveals the differing proposal values. Candidate 97 remains queued.

The verification script reproduces the private-candidate proofs and runs the EasyUC demonstrations. This model fixes the height and uses nonnegative integers to abstract valid blocks. The full application identity interface, configurable validity, channel scheduling and timer parameters, general GUC correspondence, and bit complexity require further treatment. The receipt equality concerns observations at submission. Proposal timing and published values can subsequently be observed.

## Protocol and Resource Interfaces from the Paper

`OpenPolicy` creates a fixed-height session. Its public configuration includes the application validity predicate `Valid_h`, exact timer durations by round and protocol step, and the proposer selection function. Existing demonstrations still use `legacy_config` and the diagnostic interface. Policy-configured sessions reject the earlier direct honest-action and manual timer commands.

| Paper interface | Implementation and checks |
| --- | --- |
| Private `Propose(sid,h,v)` | `submit_candidate` in [TendermintAddressed.uc](TendermintAddressed.uc) resolves ownership using the actual source port, session, and height. [AddressedPort.ec](AddressedPort.ec) checks registration authority and proves ownership comes from the binding table. The generic client port rejects an unbound `SubmitFrom`. |
| `Valid_h` and private candidate queues | [MultiRound.ec](MultiRound.ec) uses the configurable predicate for candidate selection, honest voting, and decisions. Receipts still expose metadata only. Blocks are nonnegative integers, and `-1` represents `nil`. |
| `Activate(p)` and scheduler wakeups | `Pulse p` in [SharedClock.ec](SharedClock.ec) selects an enabled protocol action from the current round and local records. Policy-configured sessions reject commands that directly select honest proposals, votes, decisions, or timers. |
| Addressed delivery and forwarding | [AddressedGExec.ec](AddressedGExec.ec) checks the session, height, recipient, and immutable record ID. Receipt caches an authenticated message. A subsequent activation advances consensus. |
| Exact timers and post-GST propagation | [SharedClock.ec](SharedClock.ec) records start times, configured durations, and generations. [PaperInterfaces.ec](PaperInterfaces.ec) extracts propagation events from executions and checks only the `max(t,GST)+Δ` obligations due within the finite prefix. |

`service_trace_pair` proves that both worlds produce the same propagation events. `service_admissibility_pair` gives the same admissibility result for each finite prefix. `paper_interface_gexec` extends stepwise pairing to the context executor with these commands. The environment-output distributions agree for any finite activation budget, without requiring the scheduler to meet the propagation condition.

[PaperInterfaceDemo.ec](PaperInterfaceDemo.ec) checks 26 commands per world. The public predicate accepts 42 and skips 41. A proposal timer starts at tick 0 and permits a `nil` vote at tick 2. Another node decides 42 after receiving quorum weight through message-ID delivery. For the same publication prefix, delivering the evidence to all three honest validators satisfies the propagation check, whereas leaving it undelivered fails the check. [paper-interfaces.uci](paper-interfaces.uci) checks actual port registration, rejection of a false ownership claim, receipt routing, and proposer activation.

The startup port registers bindings, and both worlds use identical fixed action priorities. The port execution model below states the correspondence conditions for Algorithm 1 and general ITM/GUC semantics.

## Port Execution Semantics and Real–Ideal Correspondence

| File | Proof or check |
| --- | --- |
| [GUCExecutionBridge.ec](GUCExecutionBridge.ec) | Compiles application inputs using their source ports and the binding table. Models requests, service, and replies explicitly. Three scheduler steps correspond to one executor activation, internal steps add no external observation, and views and environment outputs agree across worlds for any finite budget. |
| [GUCTransfer.ec](GUCTransfer.ec) | Transfers view and output results to an independent runtime under conditions on initial states, successive external activation boundaries, and observation or output projections. The number of internal steps between boundaries may differ. |
| [AlgorithmRuleBridge.ec](AlgorithmRuleBridge.ec) | Checks locked prevotes, block precommits, decisions, round jumps, and timeout guards against the original Tendermint Algorithm 1. Only non-proposers start proposal timers in policy-configured sessions. Existing demonstrations retain their interfaces. |
| [GUCBridgeDemo.ec](GUCBridgeDemo.ec) | Runs 12 external activations per world, corresponding to 36 scheduler steps. Checks rejection of an unregistered source, private-input receipts, public clock reads by an external session, and environment output 1 after proposal publication. Also checks that the proposer must explicitly receive its own proposal. |

`compile_environment` combines an environment program and port-binding table into a reaction function accepted by the existing executor. Registration feedback and rejections return locally to the environment. Protocol calls go through the addressed channel, and auxiliary-session clock reads return directly to the requesting session. The scheduler exposes no ports in its intermediate states. Each interaction is normalized to three steps, with unobservable padding for local actions. This count aligns finite step budgets. Bit complexity requires a separate proof.

`routed_gexec_distribution` establishes real–ideal output-distribution equality in the explicit port execution model. `transfer_gexec_to_external_runtime` gives sufficient conditions for an independent runtime. `cut_refinement_preserves_view` likewise transfers views when observations correspond at activation boundaries. A general GUC/ITM interpreter has yet to instantiate these conditions, including when its internal steps are externally silent.

The port model checks key guards from the original algorithm. A full trace correspondence also needs to relate the original algorithm's local logs and round changes within a single rule to this model's split interactions. The fixed-height model leaves initialization of the next height to the surrounding protocol. The demonstration makes explicit self-delivery observable. The PPT and post-GST termination proofs rely on their own cost and progress assumptions. See [Tendermint Algorithm 1](https://arxiv.org/abs/1807.04938v3) and the [GUC model](https://eprint.iacr.org/2006/432).

## Simulator Cost

[SimulatorCost.ec](SimulatorCost.ec) accounts for forwarding costs when the adversary is activated. Given total adversary work `C_A`, an activation budget `T`, and an upper bound `W` on the encoded frame width in bits, the cost is at most `C_A + T(8+2W)`. [PPTGExec.ec](PPTGExec.ec) proves that erasing the cost ledger gives the same output distribution as the real port model and checks a polynomial upper bound. [ResourceCost.ec](ResourceCost.ec) states the local resource assumptions, and [SimulatorCostDemo.ec](SimulatorCostDemo.ec) checks an example.

## Conditional Post-GST Termination Bound

| File | Proof or check |
| --- | --- |
| [PostGSTLiveness.ec](PostGSTLiveness.ec) | Models round entry, proposal and vote delivery, timeouts, and decisions as service relations with deadlines. Proves bounds for successful and unsuccessful rounds, the early-certificate case, accumulation over a prefix of rounds, timeout slack, and a closed form for linear timeouts. |
| [TimedDecisionTrace.ec](TimedDecisionTrace.ec) | Extracts the time, session, height, validator, round, and value of each decision from an addressed execution. Proves that the same request sequence produces identical logs in both worlds and that the same decision deadline applies when the service assumptions hold. Derives an evidence-package delivery deadline from a finite-prefix gossip check. |
| [PostGSTDemo.ec](PostGSTDemo.ec) | Checks numerical bounds of 151 for two unsuccessful rounds and 28 for none. Replays a common delivery prefix to show that timely gossip can still leave one honest validator undecided. One additional activation lets all three honest validators decide by reference time 2 in both worlds. |

Let `fail_cost = C_(r-1)+P_r+V_r+C_r+3D` and `success_cost = 4D+C_(r-1)`. Starting at the first qualifying entry time `t_s`, the bound sums the cost of the unsuccessful rounds and adds the final successful-round term. If a certificate appears earlier, the induction invariant accounts for one additional propagation delay `D`. Nonnegative unsuccessful-round costs and monotonicity of the successful-round term allow the maximum waiting-round count to replace the actual successful-round offset.

The termination bound assumes service guarantees for individual protocol actions. Finite-prefix gossip implies delivery of the original evidence. Servicing all enabled honest actions, meeting the proposer's lock-evidence condition, establishing the first entry into a fresh round and the preceding-round startup conditions, and fully aligning timing with Algorithm 1 require corresponding execution proofs. The finite demonstrations check recorded deadlines and decisions.
