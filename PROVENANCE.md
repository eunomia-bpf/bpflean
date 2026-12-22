# Provenance

The repository is distributed under [Apache-2.0](LICENSE).

- [IETF RFC 9669](https://www.rfc-editor.org/rfc/rfc9669.html) supplies the
  instruction definitions, encoding constraints, conformance groups and
  platform boundaries. The implementation and opcode tables express these rules
  independently. The RFC carries the IETF Trust legal provisions linked in its
  copyright notice.
- [Lean 4.36.0](https://github.com/leanprover/lean4/tree/v4.36.0) supplies
  core, Std, Lake and the kernel. Bit vectors give fixed-width arithmetic.
  Structural recursion on fuel makes program execution total.
- [x86lean](https://github.com/eunomia-bpf/x86lean/tree/28640eb74b85dba563de7099bf21dca138244974)
  (Apache-2.0) is the reference for package layout, documentation and
  dependency auditing. [AxiomGate.lean](AxiomGate.lean) adapts its
  [gate](https://github.com/eunomia-bpf/x86lean/blob/28640eb74b85dba563de7099bf21dca138244974/AxiomGate.lean)
  to the local search path, executable name, count reporting and isolated fixture.
- [llvmbpf verification sources](https://github.com/eunomia-bpf/llvmbpf/tree/0c8e127c85af7946ae7c171262b7e208828a7df0/verification/VerifiedBpf)
  on `refactor/pure-rust-zero-cpp-zero-cmake` were consulted for wire extraction,
  signed arithmetic and state transitions in `Rfc9669.lean` and `EbpfSem.lean`.
  No bindings, generated code or dependencies are imported from that project.
- [Alan-Jowett/bpf_conformance](https://github.com/Alan-Jowett/bpf_conformance/tree/698e379525f44cf422bc1dbd43efe8495a76ab87)
  provides the runner, assembler, protocol and expected results. The runner is
  MIT-licensed. Individual fixtures also carry Apache-2.0 notices. See
  [upstream licensing](https://github.com/Alan-Jowett/bpf_conformance/blob/698e379525f44cf422bc1dbd43efe8495a76ab87/LICENSE).
  The script fetches the pinned tree with its ELFIO submodule under `.lake`.
  No suite sources are redistributed here.
