import OneSymmetricProof

namespace PEqualNP.Lease125030FastLower.R5Supportbefbc002f
open PEqualNP.Lease125030FastLower
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def R5Supportbefbc002f_inputs : List W := [⟨0x2f, 0x1ffffffff, (Nat.lor (Nat.shiftLeft 0x300600c 64) 0x180300600c01803), 0x1ff3fe7fc, (Nat.lor (Nat.shiftLeft 0x300600c 64) 0x1803007ff3fe7fc), 0x0, 0x0, 0x0⟩, ⟨0xbc0000, (Nat.lor (Nat.shiftLeft 0x3 64) 0xfffffffe00000000), (Nat.lor (Nat.shiftLeft 0xc018030 64) 0x600c0180300600c), (Nat.lor (Nat.shiftLeft 0x3 64) 0xf9ff3fe600000000), (Nat.lor (Nat.shiftLeft 0xc018033 64) 0xf9ff3fe60300600c), 0x41000, 0x0, 0x41000⟩, ⟨0x2f000000, (Nat.lor (Nat.shiftLeft 0xfffffc 64) 0x0), (Nat.lor (Nat.shiftLeft 0x700e01c0 64) 0x380700e01c038070), (Nat.lor (Nat.shiftLeft 0xf1fe3c 64) 0x0), (Nat.lor (Nat.shiftLeft 0x70f1fe3c 64) 0x380700e01c038070), 0x0, 0x0, 0x0⟩, ⟨0x41040001, (Nat.lor (Nat.shiftLeft 0x1ffc 64) 0xffe00000000), (Nat.lor (Nat.shiftLeft 0x81102204 64) 0x4088110220440881), (Nat.lor (Nat.shiftLeft 0x1df8 64) 0xefc00000000), (Nat.lor (Nat.shiftLeft 0x81103df8 64) 0x40881efc20440881), 0x0, 0x0, 0x0⟩, ⟨0x82080002, (Nat.lor (Nat.shiftLeft 0x7ff000000 64) 0x7ff00000000000), (Nat.lor (Nat.shiftLeft 0x12024048 64) 0x901202404809012), (Nat.lor (Nat.shiftLeft 0x7ed000000 64) 0x7ed00000000000), (Nat.lor (Nat.shiftLeft 0x7ed024048 64) 0x97ed02404809012), 0x0, 0x0, 0x0⟩, ⟨0x104100004, 0x7ff, (Nat.lor (Nat.shiftLeft 0x124248490 64) 0x9212424849092124), 0x6db, (Nat.lor (Nat.shiftLeft 0x124248490 64) 0x92124248490926db), 0x41001001, 0x0, 0x41001001⟩, ⟨0x208200008, (Nat.lor (Nat.shiftLeft 0xffe000 64) 0x3ff800), (Nat.lor (Nat.shiftLeft 0x208410821 64) 0x420841082104208), (Nat.lor (Nat.shiftLeft 0xbee000 64) 0x2fb800), (Nat.lor (Nat.shiftLeft 0x208bee821 64) 0x4208410822fba08), 0x0, 0x0, 0x0⟩, ⟨0x820800020, (Nat.lor (Nat.shiftLeft 0x3 64) 0xff800001ffc00000), (Nat.lor (Nat.shiftLeft 0x440881102 64) 0x2044088110220440), (Nat.lor (Nat.shiftLeft 0x1 64) 0xdf800000efc00000), (Nat.lor (Nat.shiftLeft 0x440881101 64) 0xdfc40880efe20440), 0x40040, 0x0, 0x40040⟩]
def R5Supportbefbc002f_lanes : List (Nat × Nat) := [(0xaebac002b, 10), (0x3cf3c000f, 10), (0xaeb00002b, 9), (0x3cf00000f, 9), (0xaeba40029, 9), (0x8eba4002b, 9)]
abbrev R5Supportbefbc002f_roots : List St :=
  (R5Supportbefbc002f_inputs.sublists.filter (okRoot (Nat.lor (Nat.shiftLeft 0x7ffffffff 64) 0xffffffffffffffff) 0x820820820 0x861861820 10)).map
    (fun l => ⟨0, Nat.sub 0x861861820 (sumC l), l⟩)
abbrev R5Supportbefbc002f_goal : St → Bool := fun s => !isGoalW 0x898c002c s.ws
abbrev R5Supportbefbc002f_kids (k : Nat) : St → List St := kidsL 0xbefbc002f (Nat.lor (Nat.shiftLeft 0x7ffffffff 64) 0xffffffffffffffff) 0x820820820 k
abbrev R5Supportbefbc002f_check (k : Nat) (s : St) : Bool :=
  !noptF 0xbefbc002f 0x898c002c 0xb66300003 (Nat.lor (Nat.shiftLeft 0x7ffffffff 64) 0xffffffffffffffff) 0x820820820 k s.ls s.pz s.ws

lemma R5Supportbefbc002f_valid :
    checkNodeOf rawNoR5 0xbefbc002f 0x898c002c 0xb66300003 (Nat.lor (Nat.shiftLeft 0x7ffffffff 64) 0xffffffffffffffff) 0x820820820 0x861861820
      10 R5Supportbefbc002f_lanes R5Supportbefbc002f_inputs = true := by decide +kernel

def permutations : List CellSwaps := []
abbrev roles := rawNoR5
abbrev cell : Nat := 0xbefbc002f
abbrev target : Nat := 0x898c002c
abbrev neg : Nat := 0xb66300003
abbrev pairBits : Nat := (Nat.lor (Nat.shiftLeft 0x7ffffffff 64) 0xffffffffffffffff)
abbrev guard : Nat := 0x820820820
abbrev budget : Nat := 10
abbrev inputRoles := listedInputs roles cell
abbrev lanes := R5Supportbefbc002f_lanes
abbrev roots := R5Supportbefbc002f_roots
abbrev computed (k : Nat) (s : Bool × St) : Bool :=
  !fastReachOne inputRoles lanes cell target neg pairBits guard k s.1 s.2
abbrev refuted (s : St) : Bool :=
  !reachRootOne permutations inputRoles lanes cell target neg pairBits guard budget s
abbrev children (k : Nat) := oneKids inputRoles lanes cell pairBits guard k
def first : List (Bool × St) :=
  roots.flatMap (symmetricOneKids permutations inputRoles lanes cell pairBits guard 9)
theorem labelCheck : roots.all (fun s => !(minimumRoot permutations s && isGoalW target s.ws)) = true :=
  by decide +kernel
theorem certifyRoot (allChecked : first.all (computed 9) = true) : roots.all refuted = true :=
  expandSymmetricOne permutations inputRoles lanes 0xbefbc002f 0x898c002c 0xb66300003 (Nat.lor (Nat.shiftLeft 0x7ffffffff 64) 0xffffffffffffffff) 0x820820820 7 roots labelCheck allChecked
theorem legalSymmetries :
    ∀ sw ∈ permutations, ∃ sym : MaskSymmetry cell target (avMOf roles cell), sym.swaps = sw := by
  intro sw hp
  simp only [permutations, List.mem_cons, List.not_mem_nil, or_false] at hp

theorem conclude
    (validCuts : ∀ p ∈ lanes, SubRefuteOneOf roles p.1 (p.2-1))
    (checked : roots.all refuted = true) : SubRefuteOneOf roles cell budget :=
  prove_submat_one_symmetric R5Supportbefbc002f_valid validCuts legalSymmetries checked

end PEqualNP.Lease125030FastLower.R5Supportbefbc002f
