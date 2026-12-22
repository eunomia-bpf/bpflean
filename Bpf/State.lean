import Bpf.Decode

namespace Bpf

abbrev Word := BitVec 64
abbrev RegFile := Reg → Word
abbrev Memory := Word → BitVec 8

def RegFile.get (rs : RegFile) (r : Reg) : Word := rs r

def RegFile.set (rs : RegFile) (r : Reg) (x : Word) : RegFile :=
  fun q => if q = r then x else rs q

def loadLE (m : Memory) (a : Word) (n : Nat) : Word :=
  (List.range n).foldl (fun v i =>
    v ||| ((m (a + BitVec.ofNat 64 i)).setWidth 64 <<< (8*i))) 0

def storeLE (m : Memory) (a : Word) (n : Nat) (v : Word) : Memory :=
  fun b => if (b - a).toNat < n then (v >>> (8 * (b - a).toNat)).setWidth 8 else m b

def reverseBytes (n : Nat) (v : Word) : Word :=
  (List.range n).foldl (fun x i =>
    (x <<< 8) ||| ((v >>> (8*i)) &&& 255)) 0

structure Frame where
  retPc : Nat
  r6 : Word
  r7 : Word
  r8 : Word
  r9 : Word
  framePtr : Word

inductive Fault where
  | decode (reason : DecodeError)
  | badPc | readOnly | depth | memory | unresolved
  deriving DecidableEq, Repr

structure State where
  pc : Nat := 0
  regs : RegFile := fun _ => 0
  mem : Memory := fun _ => 0
  frames : List Frame := []
  halted : Bool := false
  fault : Option Fault := none

inductive Endianness where
  | little | big
  deriving DecidableEq, Repr

/-- Platform services. A missing service faults. Access receives address,
    byte count and a write flag. Packet indices are relative to packet data. -/
structure Oracle where
  helper : HelperKind → Int32 → RegFile → Memory → Option (Word × Memory) :=
    fun _ _ _ _ => none
  resolve : Pseudo → Int32 → Int32 → Nat → Option Word := fun _ _ _ _ => none
  packet : Word → MemSize → Option Word := fun _ _ => none
  stackBase : Nat → Word := fun depth => 0x10000 - BitVec.ofNat 64 (512 * depth)
  access : Word → Nat → Bool → Bool := fun _ _ _ => true
  host : Endianness := .little

end Bpf
