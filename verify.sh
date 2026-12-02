#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
easycrypt=${EASYCRYPT:-easycrypt}
dsl_dir=${EASYUC_DSL_DIR:-../EasyUC/uc-dsl}
ucdsl=${UCDSL:-$dsl_dir/bin/ucdsl}
if [[ ! -x "$ucdsl" && -z ${UCDSL:-} ]]; then
  ucdsl=ucdsl
fi
if ! command -v "$easycrypt" >/dev/null || ! command -v "$ucdsl" >/dev/null; then
  echo 'Install EasyCrypt and build ucdsl, or set EASYCRYPT and UCDSL to their executable paths.' >&2
  exit 1
fi
if [[ ! -d "$dsl_dir/prelude" || ! -d "$dsl_dir/common" ]]; then
  echo 'Set EASYUC_DSL_DIR to the EasyUC uc-dsl directory.' >&2
  exit 1
fi

"$easycrypt" config 2>&1 | sed -n '1p'
"$ucdsl" -version
"$easycrypt" compile -script -no-eco WeightedQuorum.ec
printf '%s\n' 'PASS EasyCrypt: weighted inclusion-exclusion, strict intersection bound, honest overlap, certificate uniqueness'
"$easycrypt" compile -script -no-eco SingleRound.ec
printf '%s\n' 'PASS EasyCrypt: single honest precommit, authenticated delivery, certified decisions, same-round agreement, replay idempotence'

"$ucdsl" -I "$dsl_dir/prelude" -I "$dsl_dir/common" -units TendermintRound.uc
printf '%s\n' 'PASS EasyUC: original same-round model passes type and unit checking'
"$ucdsl" -I "$dsl_dir/prelude" -I "$dsl_dir/common" -batch demo.uci
assertions=$(awk '/^assert / { n++ } END { print n+0 }' demo.uci)
printf 'PASS EasyUC: original same-round demo, %s interpreter assertions\n' "$assertions"
printf '%s\n' \
  '  Voters: weights (3,2,2,2); Byzantine voter 3; quorum weight > 6.' \
  '  Honest node 1: weight 3 before and after a replay; weight 5 is insufficient; weight 7 enables Decide(1,42).' \
  '  Honest nodes 0 and 2 also emit Decide for block 42 (certificate weights 9 and 7).' \
  '  Byzantine equivocation is accepted under its own identity; unpublished delivery and repeat honest precommit are rejected.'


"$easycrypt" compile -script -no-eco RoundSimulation.ec
printf '%s\n' 'PASS EasyCrypt: real/ideal single-step equivalence and adaptive single-round transcript and view-distribution equality'
printf '%s\n' '  Weighted same-round agreement proves the ideal decision guard cannot suppress a legal real decision.'

"$ucdsl" -I "$dsl_dir/prelude" -I "$dsl_dir/common" -units TendermintSimulation.uc
printf '%s\n' 'PASS EasyUC: real validators, ideal functionality, and simulator pass type and unit checking'
"$ucdsl" -I "$dsl_dir/prelude" -I "$dsl_dir/common" -batch simulation-demo.uci
assertions=$(awk '/^assert / { n++ } END { print n+0 }' simulation-demo.uci)
printf 'PASS EasyUC: paired real/ideal demo, %s interpreter assertions\n' "$assertions"
printf '%s\n' \
  '  Candidate 42 is absent from the startup receipt and first appears in the honest proposal.' \
  '  A guessed unpublished record and a forged honest publication are rejected.' \
  '  Both worlds decide block 42 after weight seven arrives; a replay does not create quorum.'

"$easycrypt" compile -script -no-eco MultiRound.ec
printf '%s\n' 'PASS EasyCrypt: retained locks, certified earlier PoLC, and agreement across any rounds of one height'
"$easycrypt" compile -script -no-eco MultiRoundSimulation.ec
printf '%s\n' 'PASS EasyCrypt: cross-round decision guard, adaptive transcript equality, and view-distribution equality'
"$easycrypt" compile -script -no-eco MultiRoundDemo.ec
printf '%s\n' 'PASS EasyCrypt: 38 commands and expected notices in each world, covering rounds 0, 1, and 2'
"$easycrypt" compile -script -no-eco MultiRoundRoute.ec
printf '%s\n' 'PASS EasyCrypt: concrete interpreter rewrite equations derived from the checked transitions'
"$ucdsl" -I "$dsl_dir/prelude" -I "$dsl_dir/common" -units TendermintMultiRound.uc
printf '%s\n' 'PASS EasyUC: multi-round real, ideal, and simulator unit checking'
"$ucdsl" -I "$dsl_dir/prelude" -I "$dsl_dir/common" -batch multi-round-demo.uci
assertions=$(awk '/^assert / { n++ } END { print n+0 }' multi-round-demo.uci)
printf 'PASS EasyUC: multi-round paired routing, %s interpreter assertions\n' "$assertions"
printf '%s\n' \
  '  A round-0 lock survives round advance and nil; a conflicting proposal and an unsupported valid-round are rejected.' \
  '  A lagging node catches up and accepts a proposal only after matching old prevotes arrive.' \
  '  Both worlds decide block 42 using a round-0 certificate while the deciding node is in round 2.'

"$easycrypt" compile -script -no-eco SharedClock.ec
printf '%s\n' 'PASS EasyCrypt: timed session simulation, shared-clock authority, session isolation, and finite GEXEC output equality'
"$easycrypt" compile -script -no-eco SharedClockDemo.ec
printf '%s\n' 'PASS EasyCrypt: 54 commands and expected notices in each world across two interleaved sessions'
"$easycrypt" compile -script -no-eco SharedClockRoute.ec
printf '%s\n' 'PASS EasyCrypt: shared-clock interpreter equations derived from the checked transitions'
"$ucdsl" -I "$dsl_dir/prelude" -I "$dsl_dir/common" -units TendermintSharedClock.uc
printf '%s\n' 'PASS EasyUC: shared-clock real, ideal, and simulator unit checking'
"$ucdsl" -I "$dsl_dir/prelude" -I "$dsl_dir/common" -batch shared-clock-demo.uci
assertions=$(awk '/^assert / { n++ } END { print n+0 }' shared-clock-demo.uci)
printf 'PASS EasyUC: shared-clock paired routing, %s interpreter assertions\n' "$assertions"
printf '%s\n' \
  '  Both sessions read one global clock but have independent starts, generations, and authenticated records.' \
  '  The three timer phases gate nil prevote, nil precommit, and ordinary round advance.' \
  '  The other session independently decides block 77; the shared clock remains at 6.'

"$easycrypt" compile -script -no-eco AddressedGExec.ec
printf '%s\n' 'PASS EasyCrypt: addressed delivery, immutable records, authenticated forwarding, trace projection, and addressed GEXEC equality'
"$easycrypt" compile -script -no-eco AddressedDemo.ec
printf '%s\n' 'PASS EasyCrypt: 37 addressed commands and expected outputs in each world'
"$easycrypt" compile -script -no-eco AddressedRoute.ec
printf '%s\n' 'PASS EasyCrypt: addressed interpreter equations derived from the checked transitions'
"$ucdsl" -I "$dsl_dir/prelude" -I "$dsl_dir/common" -units TendermintAddressed.uc
printf '%s\n' 'PASS EasyUC: addressed real, ideal, and simulator unit checking'
"$ucdsl" -I "$dsl_dir/prelude" -I "$dsl_dir/common" -batch addressed-demo.uci
assertions=$(awk '/^assert / { n++ } END { print n+0 }' addressed-demo.uci)
printf 'PASS EasyUC: addressed paired routing, %s interpreter assertions\n' "$assertions"
printf '%s\n' \
  '  Wrong session, height, recipient, unissued IDs, and raw-payload delivery attempts are refused.' \
  '  Forwarding preserves the original sender and payload. Replays and fresh forwarding IDs still count by sender.' \
  '  Both worlds decide block 42 and observe the same shared time.'

"$easycrypt" compile -script -no-eco ContextGExec.ec
printf '%s\n' 'PASS EasyCrypt: separate environment, adversary, and auxiliary activations; relay simulation; and equal context output distributions'
printf '%s\n' '  Read-only auxiliary clock access, direct decision routing, and activation-to-wire trace projection and count.'
"$easycrypt" compile -script -no-eco ContextDemo.ec
printf '%s\n' 'PASS EasyCrypt: both external-context runs use 16 wire calls over 22 activations, decide block 42, and then halt with true'

"$easycrypt" compile -script -no-eco PrivateCandidates.ec
printf '%s\n' 'PASS EasyCrypt: run-time private candidate queues, value-independent receipts, and finite GEXEC equality'
"$easycrypt" compile -script -no-eco PrivateCandidateDemo.ec
printf '%s\n' \
  'PASS EasyCrypt: matching receipt-only prefixes for candidates 42 and 99 in both worlds' \
  '  The wrong height and corrupted owner are refused. An invalid input receives the same kind of receipt.' \
  '  The first valid candidate is exposed at proposal publication; the later candidate remains queued.'

"$easycrypt" compile -script -no-eco PaperInterfaces.ec
printf '%s\n' 'PASS EasyCrypt: configured validity, owner-only activation, exact timers, service-trace agreement, and GEXEC equality'
"$easycrypt" compile -script -no-eco PaperInterfaceDemo.ec
printf '%s\n' \
  'PASS EasyCrypt: 26 interface commands in each world, including bound input, a timed nil prevote, and a decision' \
  '  Both worlds supply the same evidence for the finite-prefix gossip condition.'
"$easycrypt" compile -script -no-eco -I "$dsl_dir/prelude" AddressedPort.ec
printf '%s\n' 'PASS EasyCrypt: registration authority and application-port binding provenance'
"$ucdsl" -I "$dsl_dir/prelude" -I "$dsl_dir/common" -batch paper-interfaces.uci
assertions=$(awk '/^assert / { n++ } END { print n+0 }' paper-interfaces.uci)
printf 'PASS EasyUC: bound application ports, private receipt routing, and owner activation, %s interpreter assertions\n' "$assertions"

"$easycrypt" compile -script -no-eco AlgorithmRuleBridge.ec
printf '%s\n' 'PASS EasyCrypt: Algorithm 1 guard correspondence for locked prevotes, block precommits, decisions, and exact timeout rules'
"$easycrypt" compile -script -no-eco -I "$dsl_dir/prelude" GUCExecutionBridge.ec
printf '%s\n' 'PASS EasyCrypt: port-bound inputs, silent dispatch, boundary view equality, and routed GEXEC distribution equality'
"$easycrypt" compile -script -no-eco -I "$dsl_dir/prelude" GUCTransfer.ec
printf '%s\n' 'PASS EasyCrypt: conditional GEXEC and view transfer for an external runtime with matching activation cuts'
"$easycrypt" compile -script -no-eco -I "$dsl_dir/prelude" GUCBridgeDemo.ec
printf '%s\n' \
  'PASS EasyCrypt: 12 external turns over 36 dispatch steps in each world, with matching views and final true bit' \
  '  The run checks input ownership, receipt routing, and a read of the shared clock by an auxiliary session.' \
  '  Explicit self-delivery is isolated as an Algorithm 1 timing correspondence obligation.'

"$easycrypt" compile -script -no-eco SimulatorCost.ec
printf '%s\n' 'PASS EasyCrypt: priced simulator erasure, one A call per adversarial activation, and linear frame-copy overhead'
"$easycrypt" compile -script -no-eco ResourceCost.ec
printf '%s\n' 'PASS EasyCrypt: history and queue growth, selector length, channel appends, and bounded local resource charges'
"$easycrypt" compile -script -no-eco -I "$dsl_dir/prelude" PPTGExec.ec
printf '%s\n' 'PASS EasyCrypt: costed GEXEC projects to the real output distribution and the stated cost families have polynomial bounds'
"$easycrypt" compile -script -no-eco -I "$dsl_dir/prelude" SimulatorCostDemo.ec
printf '%s\n' \
  'PASS EasyCrypt: simulator-cost replay produces true and records three charged adversarial activations' \
  '  The ledger has 15 assigned adversary units and 448 bit-copy and dispatch units, for a total of 463 model units.'

"$easycrypt" compile -script -no-eco PostGSTLiveness.ec
printf '%s\n' 'PASS EasyCrypt: successful and unsuccessful round service chains, early-certificate case, accumulated post-GST bound, and affine closed form'
"$easycrypt" compile -script -no-eco TimedDecisionTrace.ec
printf '%s\n' 'PASS EasyCrypt: gossip receipt and evidence deadlines, timed decision trace equality, and conditional deadline transfer'
"$easycrypt" compile -script -no-eco PostGSTDemo.ec
printf '%s\n' \
  'PASS EasyCrypt: paper bound example 151, empty failure window 28, and matching timed decisions in both worlds' \
  '  On-time gossip alone leaves validator 2 undecided. Activating it at time 2 completes all three honest decisions for block 42.'
