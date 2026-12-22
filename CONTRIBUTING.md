# Contributing

Use the pinned toolchain and run the [validation commands](README.md#reproduce-validation)
from the project root. Keep proofs in Lean core and Std. Import new modules
through the matching root so a plain `lake build` elaborates them.

For an instruction change, cite the relevant RFC section, cover the wire
fields and reserved encodings, update execution and the write set, and add
a concrete kernel witness. Keep [coverage](docs/COVERAGE.md) aligned with the
proofs. For a suite update, review the upstream diff and explain any change
in group selection, test count or expected behavior.

Report the declaration count, negative fixture result and runner totals in
the pull request. Describe any platform assumptions that changed.
