import OneSymmetricProof

namespace PEqualNP.Lease125030FastLower.R5Supportefbec003b
open PEqualNP.Lease125030FastLower
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def R5Supportefbec003b_inputs : List W := [⟨0x3b, 0x7ffffff, (Nat.lor (Nat.shiftLeft 0xc060301 64) 0x80c06030180c0603), 0x7f3f9fc, (Nat.lor (Nat.shiftLeft 0xc060301 64) 0x80c060301ff3f9fc), 0x0, 0x0, 0x0⟩, ⟨0xec0000, 0x7ffffffff8000000, (Nat.lor (Nat.shiftLeft 0x10080402 64) 0x100804020100804), 0x7eff7fbfd8000000, (Nat.lor (Nat.shiftLeft 0x10080402 64) 0x7eff7fbfd8100804), 0x41000000, 0x0, 0x41000000⟩, ⟨0x3b000000, (Nat.lor (Nat.shiftLeft 0x1ffff 64) 0x8000000000000000), (Nat.lor (Nat.shiftLeft 0xe070381c 64) 0xe070381c0e07038), (Nat.lor (Nat.shiftLeft 0x1c7e3 64) 0x8000000000000000), (Nat.lor (Nat.shiftLeft 0xe071c7e3 64) 0x8e070381c0e07038), 0x0, 0x0, 0x0⟩, ⟨0x41040001, (Nat.lor (Nat.shiftLeft 0xff 64) 0x8000000ff8000000), (Nat.lor (Nat.shiftLeft 0x104824120 64) 0x9048241209048241), (Nat.lor (Nat.shiftLeft 0xdf 64) 0xdf0000000), (Nat.lor (Nat.shiftLeft 0x1048241df 64) 0x1048241df1048241), 0x1, 0x0, 0x1⟩, ⟨0x82080002, (Nat.lor (Nat.shiftLeft 0x3fe0000 64) 0x1ff000000000), (Nat.lor (Nat.shiftLeft 0x28140a05 64) 0x28140a05028140a), (Nat.lor (Nat.shiftLeft 0x3ea0000 64) 0x1f5000000000), (Nat.lor (Nat.shiftLeft 0x2bea0a05 64) 0x2815f505028140a), 0x40, 0x0, 0x40⟩, ⟨0x208200008, (Nat.lor (Nat.shiftLeft 0x1ff00 64) 0x1ff), (Nat.lor (Nat.shiftLeft 0x211088442 64) 0x2110884422110884), (Nat.lor (Nat.shiftLeft 0x17b00 64) 0x17b), (Nat.lor (Nat.shiftLeft 0x211097b42 64) 0x211088442211097b), 0x0, 0x0, 0x0⟩, ⟨0x410400010, (Nat.lor (Nat.shiftLeft 0x7fc000000 64) 0x3fe0000003fe00), (Nat.lor (Nat.shiftLeft 0x40201008 64) 0x402010080402010), (Nat.lor (Nat.shiftLeft 0x7bc000000 64) 0x3de0000003de00), (Nat.lor (Nat.shiftLeft 0x7bc201008 64) 0x43de1008043de10), 0x41040001000, 0x0, 0x41040001000⟩, ⟨0x820800020, 0x7fc0000007fc0000, (Nat.lor (Nat.shiftLeft 0x482412090 64) 0x4824120904824120), 0x37c00000037c0000, (Nat.lor (Nat.shiftLeft 0x482412090 64) 0x37e41209037e4120), 0x40000, 0x0, 0x40000⟩]
def R5Supportefbec003b_lanes : List (Nat × Nat) := [(0xebae8003a, 10), (0xe79e40039, 10), (0xaebac002b, 10), (0x6db6c001b, 10), (0xefb00003b, 10), (0xaeb00002b, 9), (0xaeba40029, 9), (0x8eba4002b, 9)]
abbrev R5Supportefbec003b_roots : List St :=
  (R5Supportefbec003b_inputs.sublists.filter (okRoot (Nat.lor (Nat.shiftLeft 0x7ffffffff 64) 0xffffffffffffffff) 0x820820820820 0x861860820820 10)).map
    (fun l => ⟨0, Nat.sub 0x861860820820 (sumC l), l⟩)
abbrev R5Supportefbec003b_goal : St → Bool := fun s => !isGoalW 0x489cc0038 s.ws
abbrev R5Supportefbec003b_kids (k : Nat) : St → List St := kidsL 0xefbec003b (Nat.lor (Nat.shiftLeft 0x7ffffffff 64) 0xffffffffffffffff) 0x820820820820 k
abbrev R5Supportefbec003b_check (k : Nat) (s : St) : Bool :=
  !noptF 0xefbec003b 0x489cc0038 0xa72200003 (Nat.lor (Nat.shiftLeft 0x7ffffffff 64) 0xffffffffffffffff) 0x820820820820 k s.ls s.pz s.ws

lemma R5Supportefbec003b_valid :
    checkNodeOf rawNoR5 0xefbec003b 0x489cc0038 0xa72200003 (Nat.lor (Nat.shiftLeft 0x7ffffffff 64) 0xffffffffffffffff) 0x820820820820 0x861860820820
      10 R5Supportefbec003b_lanes R5Supportefbec003b_inputs = true := by decide +kernel

def permutations : List CellSwaps := []
abbrev roles := rawNoR5
abbrev cell : Nat := 0xefbec003b
abbrev target : Nat := 0x489cc0038
abbrev neg : Nat := 0xa72200003
abbrev pairBits : Nat := (Nat.lor (Nat.shiftLeft 0x7ffffffff 64) 0xffffffffffffffff)
abbrev guard : Nat := 0x820820820820
abbrev budget : Nat := 10
abbrev inputRoles := listedInputs roles cell
abbrev lanes := R5Supportefbec003b_lanes
abbrev roots := R5Supportefbec003b_roots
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
  expandSymmetricOne permutations inputRoles lanes 0xefbec003b 0x489cc0038 0xa72200003 (Nat.lor (Nat.shiftLeft 0x7ffffffff 64) 0xffffffffffffffff) 0x820820820820 7 roots labelCheck allChecked
theorem legalSymmetries :
    ∀ sw ∈ permutations, ∃ sym : MaskSymmetry cell target (avMOf roles cell), sym.swaps = sw := by
  intro sw hp
  simp only [permutations, List.mem_cons, List.not_mem_nil, or_false] at hp

theorem conclude
    (validCuts : ∀ p ∈ lanes, SubRefuteOneOf roles p.1 (p.2-1))
    (checked : roots.all refuted = true) : SubRefuteOneOf roles cell budget :=
  prove_submat_one_symmetric R5Supportefbec003b_valid validCuts legalSymmetries checked

end PEqualNP.Lease125030FastLower.R5Supportefbec003b
