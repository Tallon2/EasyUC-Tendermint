# EasyUC Tendermint

This artifact uses EasyCrypt and EasyUC to verify a weighted, multi-round
Tendermint model with static Byzantine voting weight below one third.
Each consensus session runs at a fixed height, and concurrent sessions
share a reference clock.

## Source structure

| Files | Purpose |
| --- | --- |
| `*.ec` | EasyCrypt models and proofs for weighted agreement, real–ideal equivalence, simulator cost, and conditional termination. |
| `*.uc` | EasyUC interfaces for the real protocol, ideal functionality, and simulator. |
| `*.uci` and `*Demo.ec` | Executable scenarios and assertions for the modeled protocol and its interfaces. |
| [verify.sh](verify.sh) | Entry point for running all proof and scenario checks. |

## Verification results

All **40 checks** passed in the recorded run. The proofs establish
cross-round agreement and equality of the environment's output
distributions for any finite activation budget in the modeled port
executions. They also bound the relay simulator's overhead and establish
a post-GST termination bound under the stated message-delivery,
activation, and round-service assumptions. The executable scenarios
exercise representative voting, message replay, and timed executions.

See the full [verification log](verification.log).

## Reproduce

Build [EasyCrypt](https://github.com/EasyCrypt/easycrypt/tree/761aaf25)
and the [EasyUC interpreter](https://github.com/easyuc/EasyUC/tree/97be5322/uc-dsl)
at the linked revisions. From the repository root, run:

```bash
EASYUC_DSL_DIR=/absolute/path/to/EasyUC/uc-dsl ./verify.sh
```

Use `EASYCRYPT` and `UCDSL` to specify the executable paths if needed.
The checks run without an external SMT solver.
