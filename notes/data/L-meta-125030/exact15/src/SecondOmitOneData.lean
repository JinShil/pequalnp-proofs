import OneSymmetricProof

namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def SecondOmitOne_inputs : List W := [⟨0x3f, 0xffffffffffff, (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x30 64) 0x300300300300300) 64) 0x3003003003003003), 0xffcffcffcffc, (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x30 64) 0x300300300300300) 64) 0x3003ffcffcffcffc), 0x0, 0x0, 0x0⟩, ⟨0xfc0000, (Nat.lor (Nat.shiftLeft 0xffffffff 64) 0xffff000000000000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc0 64) 0xc00c00c00c00c00) 64) 0xc00c00c00c00c00c), (Nat.lor (Nat.shiftLeft 0xff3ff3ff 64) 0x3ff3000000000000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc0 64) 0xc00c00cff3ff3ff) 64) 0x3ff300c00c00c00c), (Nat.lor (Nat.shiftLeft 0x104 64) 0x1040000000000000), 0x0, (Nat.lor (Nat.shiftLeft 0x104 64) 0x1040000000000000)⟩, ⟨0x3f000000, (Nat.lor (Nat.shiftLeft 0xffffff00000000 64) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf00 64) 0xf00f00f00f00f00f) 64) 0xf00f00f00f00f0), (Nat.lor (Nat.shiftLeft 0xf0ff0f00000000 64) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf00 64) 0xf0f0ff0f0f00f00f) 64) 0xf00f00f00f00f0), 0x0, 0x0, 0x0⟩, ⟨0x41040001, (Nat.lor (Nat.shiftLeft 0xfff00000000 64) 0xfff000000000000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1011 64) 0x110110110110110) 64) 0x1101101101101101), (Nat.lor (Nat.shiftLeft 0xefe00000000 64) 0xefe000000000000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1011 64) 0x1101efe10110110) 64) 0x1efe101101101101), 0x1000000, 0x0, 0x1000000⟩, ⟨0x82080002, (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf 64) 0xff000000000000ff) 64) 0xf000000000000000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x120 64) 0x1201201201201201) 64) 0x2012012012012012), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf 64) 0xed000000000000fe) 64) 0xd000000000000000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12f 64) 0xed012012012012fe) 64) 0xd012012012012012), 0x40000000, 0x0, 0x40000000⟩, ⟨0x104100004, 0xfff, (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2242 64) 0x2422422422422422) 64) 0x4224224224224224), 0xddb, (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2242 64) 0x2422422422422422) 64) 0x4224224224224ddb), (Nat.lor (Nat.shiftLeft 0x104004 64) 0x40041041000001), 0x0, (Nat.lor (Nat.shiftLeft 0x104004 64) 0x40041041000001)⟩, ⟨0x208200008, (Nat.lor (Nat.shiftLeft 0xfff00000000000 64) 0xfff000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4084 64) 0x840840840840840) 64) 0x8408408408408408), (Nat.lor (Nat.shiftLeft 0xbf700000000000 64) 0xbf7000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4084 64) 0x8bf740840840840) 64) 0x8408408408bf7408), 0x40, 0x0, 0x40⟩, ⟨0x410400010, (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff0 64) 0xfff00) 64) 0xfff000000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x400 64) 0x4004004004004004) 64) 0x40040040040040), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfbf0 64) 0xfbf00) 64) 0xfbf000000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfbf0 64) 0x40040040040fbf04) 64) 0x40040fbf040040), (Nat.lor (Nat.shiftLeft 0x104104 64) 0x1001000001000), 0x0, (Nat.lor (Nat.shiftLeft 0x104104 64) 0x1001000001000)⟩, ⟨0x820800020, (Nat.lor (Nat.shiftLeft 0xfff00000 64) 0xfff000000000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8808 64) 0x8088088088088088) 64) 0x880880880880880), (Nat.lor (Nat.shiftLeft 0x77f00000 64) 0x77f000000000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8808 64) 0x8088088077f88088) 64) 0x88077f880880880), (Nat.lor (Nat.shiftLeft 0x100 64) 0x1001040000040000), 0x0, (Nat.lor (Nat.shiftLeft 0x100 64) 0x1001040000040000)⟩]
def SecondOmitOne_lanes : List (Nat × Nat) := [(0xefbec003b, 11), (0xdf7dc0037, 11), (0xbefbc002f, 11), (0x7df7c001f, 11), (0xebae8003a, 10), (0xe79e40039, 10), (0xaebac002b, 10), (0x6db6c001b, 10), (0x3cf3c000f, 10), (0xefb00003b, 10), (0x7df00001f, 10), (0xaeb00002b, 9), (0x3cf00000f, 9), (0xaeba40029, 9), (0x8eba4002b, 9)]
abbrev SecondOmitOne_roots : List St :=
  (SecondOmitOne_inputs.sublists.filter (okRoot (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffff 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) (Nat.lor (Nat.shiftLeft 0x2082082 64) 0x820820820820820) (Nat.lor (Nat.shiftLeft 0x238e38e 64) 0x28a28a28a2861861) 12)).map
    (fun l => ⟨0, Nat.sub (Nat.lor (Nat.shiftLeft 0x238e38e 64) 0x28a28a28a2861861) (sumC l), l⟩)
abbrev SecondOmitOne_goal : St → Bool := fun s => !isGoalW 0x489cc003c s.ws
abbrev SecondOmitOne_kids (k : Nat) : St → List St := kidsL 0xffffc003f (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffff 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) (Nat.lor (Nat.shiftLeft 0x2082082 64) 0x820820820820820) k
abbrev SecondOmitOne_check (k : Nat) (s : St) : Bool :=
  !noptF 0xffffc003f 0x489cc003c 0xb76300003 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffff 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) (Nat.lor (Nat.shiftLeft 0x2082082 64) 0x820820820820820) k s.ls s.pz s.ws

lemma SecondOmitOne_valid :
    checkNodeOf rawNoR5 0xffffc003f 0x489cc003c 0xb76300003 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffff 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) (Nat.lor (Nat.shiftLeft 0x2082082 64) 0x820820820820820) (Nat.lor (Nat.shiftLeft 0x238e38e 64) 0x28a28a28a2861861)
      12 SecondOmitOne_lanes SecondOmitOne_inputs = true := by decide +kernel

def permutations : List CellSwaps := []
abbrev roles := rawNoR5
abbrev cell : Nat := 0xffffc003f
abbrev target : Nat := 0x489cc003c
abbrev neg : Nat := 0xb76300003
abbrev pairBits : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffff 64) 0xffffffffffffffff) 64) 0xffffffffffffffff)
abbrev guard : Nat := (Nat.lor (Nat.shiftLeft 0x2082082 64) 0x820820820820820)
abbrev budget : Nat := 12
abbrev inputRoles := listedInputs roles cell
abbrev lanes := SecondOmitOne_lanes
abbrev roots := SecondOmitOne_roots
abbrev computed (k : Nat) (s : Bool × St) : Bool :=
  !fastReachOne inputRoles lanes cell target neg pairBits guard k s.1 s.2
abbrev refuted (s : St) : Bool :=
  !reachRootOne permutations inputRoles lanes cell target neg pairBits guard budget s
abbrev children (k : Nat) := oneKids inputRoles lanes cell pairBits guard k
def first : List (Bool × St) :=
  roots.flatMap (symmetricOneKids permutations inputRoles lanes cell pairBits guard 11)
theorem labelCheck : roots.all (fun s => !(minimumRoot permutations s && isGoalW target s.ws)) = true :=
  by decide +kernel
theorem certifyRoot (allChecked : first.all (computed 11) = true) : roots.all refuted = true :=
  expandSymmetricOne permutations inputRoles lanes 0xffffc003f 0x489cc003c 0xb76300003 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffff 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) (Nat.lor (Nat.shiftLeft 0x2082082 64) 0x820820820820820) 9 roots labelCheck allChecked
theorem legalSymmetries :
    ∀ sw ∈ permutations, ∃ sym : MaskSymmetry cell target (avMOf roles cell), sym.swaps = sw := by
  intro sw hp
  simp only [permutations, List.mem_cons, List.not_mem_nil, or_false] at hp

theorem conclude
    (validCuts : ∀ p ∈ lanes, SubRefuteOneOf roles p.1 (p.2-1))
    (checked : roots.all refuted = true) : SubRefuteOneOf roles cell budget :=
  prove_submat_one_symmetric SecondOmitOne_valid validCuts legalSymmetries checked

end PEqualNP.Lease125030FastLower.SecondOmitOne
