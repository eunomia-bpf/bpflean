# RFC 9669 coverage

The [RFC](https://www.rfc-editor.org/rfc/rfc9669.html) defines conformance groups.
Here v4 means the CPU selection of the [pinned runner](../scripts/run_conformance.sh).
Opcodes and atomic selectors below are hexadecimal. Widths and offsets are decimal.
K denotes an immediate and X a register. A dash marks an undefined form.

## Evidence by section

| Section | Definition or boundary | Kernel evidence | Compiled v4 evidence |
| --- | --- | --- | --- |
| 1, 2.1–2.4 | [Syntax](../Bpf/Syntax.lean), fixed-width words and six default groups | [Constructor witnesses](../Tests/Coverage.lean) | 312/312 |
| 3.1–3.3 | [Encode](../Bpf/Encode.lean), [Decode](../Bpf/Decode.lean), eight classes, little-endian slots | [Codec proofs](../Bpf/CodecProofs.lean), [raw vectors](../Tests/DecodeEncode.lean) | Basic and wide |
| 4.1 | `evalAlu`, `evalDivMod` | `evalDivMod_zero`, `evalDivMod_smin_neg1`, `evalAlu_shift_masked`, `step_alu32_upper_zero` | All arithmetic rows |
| 4.2 | `evalEndian`, `reverseBytes` | `step_end32_upper_zero`, `host_big` | All widths, little-endian host |
| 4.3 | `branch`, `evalJump` | `signed_branch`, `loop_terminates` | Both widths and both JA forms |
| 4.3.1–2 | `Oracle.helper`, `saveFrame`, `restore` | `local_call_exit_callee_saved`, `depth_bound` | Static and local, no BTF fixture |
| 5.1–2 | `loadLE`, `storeLE`, `load`, `store` | `store_wrap`, `memory_denied` | All legal sizes |
| 5.3 | `evalAtomic`, `fetchReg` | `step_atomic32_upper_zero`, `compare_exchange`, `cas_fetch` | All selectors at both widths |
| 5.4, 5.4.1–2 | Literal or `Oracle.resolve` | `wire_wide`, `reject_bad_pseudo_high` | Literal only |
| 5.5 | Deprecated packet operations via `Oracle.packet` | Constructor witness and round-trip | Outside default groups |
| 6 | [Trust and safety boundaries](../TRUSTBASE.md) | Frame and fault properties below | No verifier claim |
| 7.1–7.6, 8 | Registry, change procedures and references | Opcode mapping below | No additional executable rules |

[Semantics](../Bpf/Semantics.lean) defines `step`, `stepProgram` and `run`.
[Properties](../Bpf/Properties.lean) proves `run_zero`, `run_succ`, `run_add` and
`run_halted` for halted or faulted states. A slot index advances by one or two.
Branch displacements are relative to the following slot. Underflow faults.

### Shared codec and frame obligations

Every row uses `encode_size`, `decode_encode` under `Insn.wellFormed`, and
`decode_deterministic`. Both register nibbles must fit R0–R10. The decoder
requires the candidate's entire field tuple to match the input. This checks
unused fields as well as selectors. A wide continuation must have four
leading zero bytes. The [rejection theorems](../Tests/DecodeEncode.lean)
exercise malformed registers, offsets, modes, endian widths, atomics and wide slots.

[Frame](../Bpf/Frame.lean) proves `step_frame` outside `Insn.writes` and
`step_mem_frame` outside stores, atomics and helpers. `r10_preserved` applies
when R10 is outside the write set. `stepProgram_r10` covers checked execution
outside local call and exit. Faults may suppress a listed write.

## ALU and ALU64 (classes 4 and 7)

All rows write dst. ALU truncates inputs to 32 bits and zero-extends results.
ALU64 sign-extends immediate operands. Shift counts use the low five or six bits.
Division by zero yields zero and remainder by zero keeps the dividend at operation
width. For signed minimum divided by −1 the quotient is the minimum and the
remainder is zero.

| Operation | ALU K | ALU X | ALU64 K | ALU64 X | off (zero unless specified) |
| --- | --- | --- | --- | --- | --- |
| ADD | 04 | 0c | 07 | 0f | 0 |
| SUB | 14 | 1c | 17 | 1f | 0 |
| MUL | 24 | 2c | 27 | 2f | 0 |
| DIV / SDIV | 34 | 3c | 37 | 3f | 0 / 1 |
| OR | 44 | 4c | 47 | 4f | 0 |
| AND | 54 | 5c | 57 | 5f | 0 |
| LSH | 64 | 6c | 67 | 6f | 0 |
| RSH | 74 | 7c | 77 | 7f | 0 |
| NEG | 84 | — | 87 | — | imm = 0 |
| MOD / SMOD | 94 | 9c | 97 | 9f | 0 / 1 |
| XOR | a4 | ac | a7 | af | 0 |
| MOV | b4 | bc | b7 | bf | 0 |
| MOVSX | — | bc | — | bf | 8, 16 (also 32 for ALU64) |
| ARSH | c4 | cc | c7 | cf | 0 |

END writes dst. D4 converts to little-endian, DC converts to big-endian and
D7 reverses unconditionally. Each takes imm 16, 32 or 64 and clears bits
above the result. DF is reserved.

## JMP32 and JMP (classes 6 and 5)

Conditional jumps preserve all registers. Signed comparisons use two's complement.

| Operation | JMP32 K | JMP32 X | JMP K | JMP X | Displacement |
| --- | --- | --- | --- | --- | --- |
| JEQ | 16 | 1e | 15 | 1d | off16 |
| JGT | 26 | 2e | 25 | 2d | off16 |
| JGE | 36 | 3e | 35 | 3d | off16 |
| JSET | 46 | 4e | 45 | 4d | off16 |
| JNE | 56 | 5e | 55 | 5d | off16 |
| JSGT | 66 | 6e | 65 | 6d | off16 |
| JSGE | 76 | 7e | 75 | 7d | off16 |
| JLT | a6 | ae | a5 | ad | off16 |
| JLE | b6 | be | b5 | bd | off16 |
| JSLT | c6 | ce | c5 | cd | off16 |
| JSLE | d6 | de | d5 | dd | off16 |

| Opcode | Selector | Transition | Possible register writes |
| --- | --- | --- | --- |
| 05 / 06 | JA / JA32 | Branch by signed off16 / imm32 | None |
| 85 | src 0 / 2 | Static / BTF helper ID in imm | R0 |
| 85 | src 1 | Local call by signed imm32, push frame | R10 |
| 95 | EXIT | Return to saved PC or halt at top level | R6–R10 on return, R0 retained |

## LD, LDX, ST and STX (classes 0–3)

| Operation | Byte | Half | Word | Double | Effect |
| --- | --- | --- | --- | --- | --- |
| LDX MEM | 71 | 69 | 61 | 79 | Zero-extended load to dst |
| LDX MEMSX | 91 | 89 | 81 | — | Sign-extended load to dst |
| ST MEM | 72 | 6a | 62 | 7a | Store low bytes of sign-extended imm |
| STX MEM | 73 | 6b | 63 | 7b | Store low bytes of src |
| STX ATOMIC | — | — | c3 | db | Sequential read-modify-write |
| LD IMM | — | — | — | 18 | Two slots, write dst |
| LD ABS | 30 | 28 | 20 | — | Packet result to R0 |
| LD IND | 50 | 48 | 40 | — | Indexed packet result to R0 |

Regular and atomic addresses add signed off16 to the base register.
For C3 and DB, the immediate selects ADD 00/01, OR 40/41, AND 50/51,
XOR a0/a1, XCHG e1 or CMPXCHG f1. The odd encodings fetch the old value
to src except CMPXCHG, which compares with and returns the old value to
R0. A failed comparison leaves memory contents unchanged.

For 18, src selects literal (0), map by fd (1), map value by fd (2),
variable (3), code address (4), map by index (5) or map value by index (6).
Only 0, 2 and 6 use the second immediate. The resolver receives both
immediates and the current PC for platform-specific address calculation.

## Reading the test column

The runner's v4 bytecode dump at the pinned revision contains every legal
arithmetic, endian, conditional jump, regular memory and atomic form tabulated
above. Presence in an input program does not establish path coverage.
The unmodified directory also contains the separate 8d indirect-call extension.
Upstream skips that file by default. CI checks that selection and requires
312 passes with no skips on the resulting RFC set.
