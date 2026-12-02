import OneSymmetricProof

namespace PEqualNP.Lease125030FastLower.R5Supportdf7dc0037
open PEqualNP.Lease125030FastLower
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def R5Supportdf7dc0037_inputs : List W := [⟨0x37, 0x3fffffff, (Nat.lor (Nat.shiftLeft 0xc0300c0 64) 0x300c0300c0300c03), 0x3fcff3fc, (Nat.lor (Nat.shiftLeft 0xc0300c0 64) 0x300c0300ffcff3fc), 0x0, 0x0, 0x0⟩, ⟨0xdc0000, (Nat.lor (Nat.shiftLeft 0x3f 64) 0xffffffffc0000000), (Nat.lor (Nat.shiftLeft 0x10040100 64) 0x4010040100401004), (Nat.lor (Nat.shiftLeft 0x3f 64) 0xbfeffbfec0000000), (Nat.lor (Nat.shiftLeft 0x1004013f 64) 0xbfeffbfec0401004), 0x0, 0x0, 0x0⟩, ⟨0x37000000, (Nat.lor (Nat.shiftLeft 0xffc0 64) 0x0), (Nat.lor (Nat.shiftLeft 0x1e0781e07 64) 0x81e0781e0781e078), (Nat.lor (Nat.shiftLeft 0xe1c0 64) 0x0), (Nat.lor (Nat.shiftLeft 0x1e078e1c7 64) 0x81e0781e0781e078), 0x0, 0x0, 0x0⟩, ⟨0x41040001, (Nat.lor (Nat.shiftLeft 0xffc0 64) 0xffc0000000), (Nat.lor (Nat.shiftLeft 0x204812048 64) 0x1204812048120481), (Nat.lor (Nat.shiftLeft 0xdf80 64) 0xdf80000000), (Nat.lor (Nat.shiftLeft 0x20481df88 64) 0x120481df88120481), 0x0, 0x0, 0x0⟩, ⟨0x82080002, (Nat.lor (Nat.shiftLeft 0x3ff0000 64) 0x3ff0000000000), (Nat.lor (Nat.shiftLeft 0x280a0280 64) 0xa0280a0280a0280a), (Nat.lor (Nat.shiftLeft 0x3f50000 64) 0x3f50000000000), (Nat.lor (Nat.shiftLeft 0x2bf50280 64) 0xa02bf50280a0280a), 0x0, 0x0, 0x0⟩, ⟨0x104100004, 0x3ff, (Nat.lor (Nat.shiftLeft 0x451144511 64) 0x4451144511445114), 0x2eb, (Nat.lor (Nat.shiftLeft 0x451144511 64) 0x44511445114452eb), 0x0, 0x0, 0x0⟩, ⟨0x410400010, (Nat.lor (Nat.shiftLeft 0xffc000000 64) 0xffc0000000ffc00), (Nat.lor (Nat.shiftLeft 0x80200802 64) 0x80200802008020), (Nat.lor (Nat.shiftLeft 0xf7c000000 64) 0xf7c0000000f7c00), (Nat.lor (Nat.shiftLeft 0xf7c200802 64) 0xf7c2008020f7c20), 0x0, 0x0, 0x0⟩, ⟨0x820800020, (Nat.lor (Nat.shiftLeft 0x3f 64) 0xf00000003ff00000), (Nat.lor (Nat.shiftLeft 0x902409024 64) 0x902409024090240), (Nat.lor (Nat.shiftLeft 0x1b 64) 0xf00000001bf00000), (Nat.lor (Nat.shiftLeft 0x90240901b 64) 0xf90240901bf90240), 0x0, 0x0, 0x0⟩]
def R5Supportdf7dc0037_lanes : List (Nat × Nat) := []
abbrev R5Supportdf7dc0037_roots : List St :=
  (R5Supportdf7dc0037_inputs.sublists.filter (okRoot (Nat.lor (Nat.shiftLeft 0xfffffffff 64) 0xffffffffffffffff) 0x0 0x0 10)).map
    (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
abbrev R5Supportdf7dc0037_goal : St → Bool := fun s => !isGoalW 0x481cc0034 s.ws
abbrev R5Supportdf7dc0037_kids (k : Nat) : St → List St := kidsL 0xdf7dc0037 (Nat.lor (Nat.shiftLeft 0xfffffffff 64) 0xffffffffffffffff) 0x0 k
abbrev R5Supportdf7dc0037_check (k : Nat) (s : St) : Bool :=
  !noptF 0xdf7dc0037 0x481cc0034 0x976100003 (Nat.lor (Nat.shiftLeft 0xfffffffff 64) 0xffffffffffffffff) 0x0 k s.ls s.pz s.ws

lemma R5Supportdf7dc0037_valid :
    checkNodeOf rawNoR5 0xdf7dc0037 0x481cc0034 0x976100003 (Nat.lor (Nat.shiftLeft 0xfffffffff 64) 0xffffffffffffffff) 0x0 0x0
      10 R5Supportdf7dc0037_lanes R5Supportdf7dc0037_inputs = true := by decide +kernel

def permutations : List CellSwaps := []
abbrev roles := rawNoR5
abbrev cell : Nat := 0xdf7dc0037
abbrev target : Nat := 0x481cc0034
abbrev neg : Nat := 0x976100003
abbrev pairBits : Nat := (Nat.lor (Nat.shiftLeft 0xfffffffff 64) 0xffffffffffffffff)
abbrev guard : Nat := 0x0
abbrev budget : Nat := 10
abbrev inputRoles := listedInputs roles cell
abbrev lanes := R5Supportdf7dc0037_lanes
abbrev roots := R5Supportdf7dc0037_roots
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
  expandSymmetricOne permutations inputRoles lanes 0xdf7dc0037 0x481cc0034 0x976100003 (Nat.lor (Nat.shiftLeft 0xfffffffff 64) 0xffffffffffffffff) 0x0 7 roots labelCheck allChecked
theorem legalSymmetries :
    ∀ sw ∈ permutations, ∃ sym : MaskSymmetry cell target (avMOf roles cell), sym.swaps = sw := by
  intro sw hp
  simp only [permutations, List.mem_cons, List.not_mem_nil, or_false] at hp

theorem conclude
    (validCuts : ∀ p ∈ lanes, SubRefuteOneOf roles p.1 (p.2-1))
    (checked : roots.all refuted = true) : SubRefuteOneOf roles cell budget :=
  prove_submat_one_symmetric R5Supportdf7dc0037_valid validCuts legalSymmetries checked

end PEqualNP.Lease125030FastLower.R5Supportdf7dc0037
