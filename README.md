# bpflean

An executable specification of the [eBPF instruction set (RFC 9669)](https://www.rfc-editor.org/rfc/rfc9669.html)
in Lean 4.36.0. The library uses Lean core and Std, with no Mathlib dependency.
It decodes little-endian programs, executes them one instruction at a time or
with a fuel budget, and proves properties of the same definitions used by the runner.

## Quickstart

With [elan](https://github.com/leanprover/elan) on your path, run

```sh
lake build
# mov64 r0, 42 followed by exit
echo 'b7 00 00 00 2a 00 00 00 95 00 00 00 00 00 00 00' | .lake/build/bin/bpflean-conformance
# 2a
```

For a downstream Lake project, add this to `lakefile.lean` and run `lake update`.
Pin the revision you review for reproducible builds.

```lean
require bpflean from git "https://github.com/eunomia-bpf/bpflean.git" @ "feat/rfc9669-v4-spec-and-conformance"
```

```lean
import Bpf

open Bpf Bpf.Semantics

example (i : Insn) (h : i.wellFormed) :
    decodeAt (encode i) 0 = .ok (i, i.slots) :=
  decode_encode i h

#eval (run {} (encode (.alu .w64 .mov .r0 (.imm 42)) ++ encode .exit) 2 {}).regs .r0
```

## What is checked

* **Encoding.** `decode_encode` and `encode_size` cover every well-formed
  instruction and every instruction respectively. Decoding validates both
  register nibbles, discriminants, unused fields and wide continuations.
* **Execution.** The six default v4 groups cover arithmetic, jumps, memory,
  calls, endian conversion, signed operations and sequential atomics. Platform
  services and deprecated packet access use `Oracle`. See the
  [opcode tables](docs/COVERAGE.md) for exact boundaries.
* **Proofs.** Register and memory frames, upper-bit clearing, division and
  shift rules, local return and fuel composition are checked in Lean.
  The [trust boundary](TRUSTBASE.md) distinguishes these theorems from compiled tests.

## Reproduce validation

```sh
python3 scripts/check_proofs.py
lake build
lake build AxiomSelftest
.lake/build/bin/bpflean-axioms --expect-violation AxiomSelftest
.lake/build/bin/bpflean-axioms $(python3 scripts/check_proofs.py --modules)
# On Ubuntu install cmake, g++, libboost-filesystem-dev and libboost-program-options-dev
./scripts/run_conformance.sh
```

The compiled plugin passed **312/312** default v4 cases at
[698e379](https://github.com/Alan-Jowett/bpf_conformance/tree/698e379525f44cf422bc1dbd43efe8495a76ab87).
The script verifies upstream's full-directory selection first. The only extra file
is the optional `callx.data` extension, which the default runner skips. The
second run presents the 312 RFC files directly and requires 312 passes, zero
failures and zero skips. No test contents are changed.

## Repository map

| Path | Purpose |
| --- | --- |
| [Bpf](Bpf/) | Syntax, wire format, state, transitions and general theorems |
| [Tests](Tests/) | Kernel-checked byte vectors, edge cases and execution witnesses |
| [Main.lean](Main.lean) | Hex stdin plugin with positional memory or `--mem` |
| [AxiomGate.lean](AxiomGate.lean) | Declaration audit and isolated [negative fixture](AxiomSelftest.lean) |
| [scripts](scripts/) | Source policy and pinned differential runner |

[Apache-2.0](LICENSE) · [Provenance](PROVENANCE.md) · [Contributing](CONTRIBUTING.md)
