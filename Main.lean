import Bpf.Semantics

open Bpf Bpf.Semantics

private def digit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (10 + c.toLower.toNat - 'a'.toNat)
  else none

private def parseHex (text : String) : Option ByteArray := do
  let mut high := none
  let mut bytes := ByteArray.empty
  for c in text.toList do
    if c.isWhitespace then continue
    let n ← digit c
    match high with
    | none => high := some n
    | some x =>
      bytes := bytes.push (UInt8.ofNat (x * 16 + n))
      high := none
  guard high.isNone
  return bytes

private def base : Nat := 0x100000

private def services (len : Nat) : Oracle where
  -- The suite calls ktime_get_ns without inspecting its result.
  helper := fun kind id _ mem =>
    if kind == .staticId && id == 5 then some (0, mem) else none
  access := fun addr n _ =>
    let a := addr.toNat
    (a ≥ base && a + n ≤ base + len) || (a ≥ 0xee00 && a + n ≤ 0x10000)

private def initial (mem : ByteArray) : State where
  regs := fun
    | .r1 => if mem.isEmpty then 0 else BitVec.ofNat 64 base
    | .r2 => BitVec.ofNat 64 mem.size
    | .r10 => 0x10000
    | _ => 0
  mem := fun a => (mem[a.toNat - base]?.getD 0).toBitVec

def main (args : List String) : IO UInt32 := do
  let memArg := match args with
    | [] => some ""
    | [s] | ["--mem", s] => some s
    | _ => none
  let some mem := memArg.bind parseHex | IO.eprintln "invalid memory"; return 2
  let some program := parseHex (← (← IO.getStdin).readToEnd)
    | IO.eprintln "invalid bytecode"; return 2
  let result := run (services mem.size) program 1000000 (initial mem)
  if let some f := result.fault then
    IO.eprintln s!"slot {result.pc}: {repr f}"
    return 1
  unless result.halted do
    IO.eprintln "fuel exhausted"
    return 1
  IO.println (String.ofList (Nat.toDigits 16 (result.regs .r0).toNat)).toLower
  return 0
