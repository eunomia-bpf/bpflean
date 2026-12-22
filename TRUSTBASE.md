# Trust boundary

## Checked declarations

Lean 4.36.0 checks all terms in `Bpf` and `Tests`. CI enumerates the two
roots and every Lean source below them, imports the resulting modules,
and calls `Lean.collectAxioms` on every declaration owned by those modules,
including generated declarations. Each dependency set must be a subset of
`propext`, `Classical.choice`, and `Quot.sound`. The gate prints the count
and refuses a scan of zero declarations.

The [source check](scripts/check_proofs.py) bans proof holes, new assumptions,
opaque declarations, and native or bit-blasting decision tactics. Closed
computations use kernel reduction, including `decide +kernel`. The separate
`AxiomSelftest` target has one forbidden assumption. Neither root imports it.
CI demands a positive detection with `--expect-violation` before scanning
the proof modules. The audit relies on the module inventory, Lean's environment
and dependency traversal, and execution of the gate. The theorem claims rely
on the Lean kernel and the definitions and statements being the intended ones.

## Execution boundary

- `decodeAt` works in eight-byte slots. Unknown and noncanonical fields
  are rejected. `Insn.wellFormed` concerns encoding. The separate
  `stepProgram` checks fetch bounds and protects the frame pointer.
  `step` represents execution of an already selected instruction.
- Calls save R6–R9, R10 and the return PC. Eight nested local calls are
  permitted. Negative targets fault immediately. Other invalid targets
  fault on fetch. Execution can enter a loop. Fuel exhaustion returns
  the current state and the plugin treats an unfinished run as an error.
- Memory is a total byte function on wrapping 64-bit addresses. Wire and
  load/store order are little-endian. `Oracle.host` controls END conversion.
  Each atomic transition is indivisible in a single sequential execution.
  There is no concurrent memory-order or interleaving theorem.
- Platform callbacks supply helper results and memory, pseudo-load relocation,
  frame bases, access policy and legacy packet reads. The default access policy
  allows all addresses. Absent services fault. The helper ABI preserves registers
  other than R0 here. Caller-clobbered values should not be relied on across platforms.
- These definitions do not verify the Linux verifier, JIT, helper implementations,
  program safety, termination, or equivalence to a particular kernel.

## Differential evidence

The executable uses the same `run` definition. Its results additionally depend on
the compiler, runtime, CLI parser, platform setup, upstream assembler, test
expectations and runner. No correctness theorem connects compiled output to
the kernel. The plugin accepts raw hexadecimal programs, maps input at
`0x100000`, uses 512-byte frames below `0x10000`, and allows one million
steps. Static helper 5 has a deterministic zero clock value for the suite,
which discards that result. ELF loading, live platform services and indirect
`callx` are outside the plugin contract exercised here.
