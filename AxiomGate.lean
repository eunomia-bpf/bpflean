import Lean

open Lean

namespace AxiomGate

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def offenders (env : Environment) (scan : List Name) :
    CoreM (Array (Name × Array Name) × Nat) := do
  let modNames := env.header.moduleNames
  let mut out : Array (Name × Array Name) := #[]
  let mut seen := 0
  for (n, _) in env.constants.toList do
    -- only constants DECLARED in a scanned module
    let some idx := env.getModuleIdxFor? n | continue
    let some m := modNames[idx.toNat]? | continue
    unless scan.contains m do continue
    seen := seen + 1
    let ax ← collectAxioms n
    let bad := ax.filter (fun a => !allowed.contains a)
    unless bad.isEmpty do
      out := out.push (n, bad)
  return (out, seen)

end AxiomGate

def main (args : List String) : IO UInt32 := do
  let expectViolation := args.contains "--expect-violation"
  let mods := (args.filter (fun a => !a.startsWith "--")).map String.toName
  if mods.isEmpty then
    IO.eprintln "usage: bpflean-axioms [--expect-violation] <Module> [<Module> …]"
    return 2
  initSearchPath (← findSysroot) [".lake/build/lib/lean"]
  let env ← importModules (mods.map (fun m => { module := m })).toArray {}
  let ctx : Core.Context := { fileName := "<axiom-gate>", fileMap := default }
  let st : Core.State := { env }
  let ((bad, seen), _) ← (AxiomGate.offenders env mods).toIO ctx st
  let scanned := mods.map toString
  if seen == 0 then
    IO.eprintln s!"axiom-gate: REFUSED — no declaration was read from {scanned}; a scan of \
nothing is not a verdict."
    return 2
  if bad.isEmpty then
    IO.println s!"axiom-gate: CLEAN — every one of the {seen} declarations in {scanned} depends \
only on {AxiomGate.allowed.map toString}"
    if expectViolation then
      IO.eprintln "axiom-gate: ⛔ SELFTEST FAILED — a violation was EXPECTED and none was found. \
The gate cannot be trusted to fail, so it cannot be trusted to pass."
      return 1
    return 0
  else
    IO.println s!"axiom-gate: {bad.size} of {seen} declaration(s) outside the allowlist:"
    for (n, ax) in bad do
      IO.println s!"  {n}  ⟵  {ax.toList.map toString}"
    if expectViolation then
      IO.println "axiom-gate: SELFTEST PASSED — the gate fires on a real violation."
      return 0
    return 1
