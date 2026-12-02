import OneSymmetricProof

namespace PEqualNP.Lease125030FastLower.SecondOmitEleven
open PEqualNP.Lease125030FastLower
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def SecondOmitEleven_inputs : List W := [⟨0x3f, 0xffffffffffff, (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x30 64) 0x300300300300300) 64) 0x3003003003003003), 0xffcffcffcffc, (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x30 64) 0x300300300300300) 64) 0x3003ffcffcffcffc), 0x0, 0x0, 0x0⟩, ⟨0xfc0000, (Nat.lor (Nat.shiftLeft 0xffffffff 64) 0xffff000000000000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc0 64) 0xc00c00c00c00c00) 64) 0xc00c00c00c00c00c), (Nat.lor (Nat.shiftLeft 0xff3ff3ff 64) 0x3ff3000000000000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc0 64) 0xc00c00cff3ff3ff) 64) 0x3ff300c00c00c00c), 0x0, 0x0, 0x0⟩, ⟨0x3f000000, (Nat.lor (Nat.shiftLeft 0xffffff00000000 64) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf00 64) 0xf00f00f00f00f00f) 64) 0xf00f00f00f00f0), (Nat.lor (Nat.shiftLeft 0xf0ff0f00000000 64) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf00 64) 0xf0f0ff0f0f00f00f) 64) 0xf00f00f00f00f0), 0x0, 0x0, 0x0⟩, ⟨0x41040001, (Nat.lor (Nat.shiftLeft 0xfff00000000 64) 0xfff000000000000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1011 64) 0x110110110110110) 64) 0x1101101101101101), (Nat.lor (Nat.shiftLeft 0xefe00000000 64) 0xefe000000000000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1011 64) 0x1101efe10110110) 64) 0x1efe101101101101), 0x0, 0x0, 0x0⟩, ⟨0x82080002, (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf 64) 0xff000000000000ff) 64) 0xf000000000000000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x120 64) 0x1201201201201201) 64) 0x2012012012012012), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf 64) 0xed000000000000fe) 64) 0xd000000000000000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12f 64) 0xed012012012012fe) 64) 0xd012012012012012), 0x0, 0x0, 0x0⟩, ⟨0x104100004, 0xfff, (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2242 64) 0x2422422422422422) 64) 0x4224224224224224), 0xddb, (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2242 64) 0x2422422422422422) 64) 0x4224224224224ddb), 0x1, 0x0, 0x1⟩, ⟨0x208200008, (Nat.lor (Nat.shiftLeft 0xfff00000000000 64) 0xfff000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4084 64) 0x840840840840840) 64) 0x8408408408408408), (Nat.lor (Nat.shiftLeft 0xbf700000000000 64) 0xbf7000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4084 64) 0x8bf740840840840) 64) 0x8408408408bf7408), 0x0, 0x0, 0x0⟩, ⟨0x410400010, (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff0 64) 0xfff00) 64) 0xfff000000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x400 64) 0x4004004004004004) 64) 0x40040040040040), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfbf0 64) 0xfbf00) 64) 0xfbf000000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfbf0 64) 0x40040040040fbf04) 64) 0x40040fbf040040), 0x40, 0x0, 0x40⟩, ⟨0x820800020, (Nat.lor (Nat.shiftLeft 0xfff00000 64) 0xfff000000000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8808 64) 0x8088088088088088) 64) 0x880880880880880), (Nat.lor (Nat.shiftLeft 0x77f00000 64) 0x77f000000000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8808 64) 0x8088088077f88088) 64) 0x88077f880880880), 0x0, 0x0, 0x0⟩]
def SecondOmitEleven_lanes : List (Nat × Nat) := [(0xefbec003b, 11), (0xbefbc002f, 11)]
abbrev SecondOmitEleven_roots : List St :=
  (SecondOmitEleven_inputs.sublists.filter (okRoot (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffff 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 0x820 0x820 11)).map
    (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
abbrev SecondOmitEleven_goal : St → Bool := fun s => !isGoalW 0x489cc003c s.ws
abbrev SecondOmitEleven_kids (k : Nat) : St → List St := kidsL 0xffffc003f (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffff 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 0x820 k
abbrev SecondOmitEleven_check (k : Nat) (s : St) : Bool :=
  !noptF 0xffffc003f 0x489cc003c 0xb76300003 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffff 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 0x820 k s.ls s.pz s.ws

lemma SecondOmitEleven_valid :
    checkNodeOf rawNoR5 0xffffc003f 0x489cc003c 0xb76300003 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffff 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 0x820 0x820
      11 SecondOmitEleven_lanes SecondOmitEleven_inputs = true := by decide +kernel

def permutations : List CellSwaps := []
abbrev roles := rawNoR5
abbrev cell : Nat := 0xffffc003f
abbrev target : Nat := 0x489cc003c
abbrev neg : Nat := 0xb76300003
abbrev pairBits : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffff 64) 0xffffffffffffffff) 64) 0xffffffffffffffff)
abbrev guard : Nat := 0x820
abbrev budget : Nat := 11
abbrev inputRoles := listedInputs roles cell
abbrev lanes := SecondOmitEleven_lanes
abbrev roots := SecondOmitEleven_roots
abbrev computed (k : Nat) (s : Bool × St) : Bool :=
  !fastReachOne inputRoles lanes cell target neg pairBits guard k s.1 s.2
abbrev refuted (s : St) : Bool :=
  !reachRootOne permutations inputRoles lanes cell target neg pairBits guard budget s
abbrev children (k : Nat) := oneKids inputRoles lanes cell pairBits guard k
def first : List (Bool × St) :=
  roots.flatMap (symmetricOneKids permutations inputRoles lanes cell pairBits guard 10)
theorem labelCheck : roots.all (fun s => !(minimumRoot permutations s && isGoalW target s.ws)) = true :=
  by decide +kernel
theorem certifyRoot (allChecked : first.all (computed 10) = true) : roots.all refuted = true :=
  expandSymmetricOne permutations inputRoles lanes 0xffffc003f 0x489cc003c 0xb76300003 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffff 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 0x820 8 roots labelCheck allChecked
theorem legalSymmetries :
    ∀ sw ∈ permutations, ∃ sym : MaskSymmetry cell target (avMOf roles cell), sym.swaps = sw := by
  intro sw hp
  simp only [permutations, List.mem_cons, List.not_mem_nil, or_false] at hp

theorem conclude
    (validCuts : ∀ p ∈ lanes, SubRefuteOneOf roles p.1 (p.2-1))
    (checked : roots.all refuted = true) : SubRefuteOneOf roles cell budget :=
  prove_submat_one_symmetric SecondOmitEleven_valid validCuts legalSymmetries checked

end PEqualNP.Lease125030FastLower.SecondOmitEleven
