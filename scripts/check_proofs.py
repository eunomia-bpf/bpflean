"""Check the proof sources and enumerate the same module set for the gate."""
import re
import sys
from pathlib import Path

banned = re.compile(r"\b(sorry|admit|axiom|opaque|native_decide|bv_decide)\b")
files = []
for root in ("Bpf", "Tests"):
    files.append(Path(root + ".lean"))
    files.extend(sorted(Path(root).rglob("*.lean")))

errors = []
for path in files:
    for n, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if match := banned.search(line):
            errors.append(f"{path}:{n}: forbidden token {match[0]}")
if errors:
    sys.exit("\n".join(errors))
if sys.argv[1:] == ["--modules"]:
    print(" ".join(".".join(p.with_suffix("").parts) for p in files))
else:
    print(f"Checked {len(files)} proof sources")
