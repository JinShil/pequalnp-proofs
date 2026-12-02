import OneSymmetricProof

namespace PEqualNP.Lease125030FastLower.R5Support6db6c001b
open PEqualNP.Lease125030FastLower
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def R5Support6db6c001b_inputs : List W := [⟨0x1b, 0x3fff, 0x3060c183060c183, 0x3e7c, 0x3060c183060fe7c, 0x0, 0x0, 0x0⟩, ⟨0x6c0000, 0x7ffffc000, 0x408102040810204, 0x7bf7ec000, 0x4081027bf7ec204, 0x0, 0x0, 0x0⟩, ⟨0x1b000000, 0x1fff800000000, 0x183060c183060c18, 0x19f3800000000, 0x18319f3983060c18, 0x0, 0x0, 0x0⟩, ⟨0x41040001, 0x3f8001fc000, 0x2142850a142850a1, 0x2f000178000, 0x214286f2143790a1, 0x0, 0x0, 0x0⟩, ⟨0x82080002, 0xfe00000fe00000, 0xa142850a142850a, 0xea00000ea00000, 0xaea2850aea2850a, 0x0, 0x0, 0x0⟩, ⟨0x208200008, 0x1fc000000007f, 0x4489122448912244, 0xec000000003b, 0x4488ee244891223b, 0x0, 0x0, 0x0⟩, ⟨0x410400010, 0x7f000007f0003f80, 0x1020408102040810, 0x6f000006f0003780, 0x6f204086f2043790, 0x0, 0x0, 0x0⟩]
def R5Support6db6c001b_lanes : List (Nat × Nat) := []
abbrev R5Support6db6c001b_roots : List St :=
  (R5Support6db6c001b_inputs.sublists.filter (okRoot 0x7fffffffffffffff 0x0 0x0 9)).map
    (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
abbrev R5Support6db6c001b_goal : St → Bool := fun s => !isGoalW 0x4894c0018 s.ws
abbrev R5Support6db6c001b_kids (k : Nat) : St → List St := kidsL 0x6db6c001b 0x7fffffffffffffff 0x0 k
abbrev R5Support6db6c001b_check (k : Nat) (s : St) : Bool :=
  !noptF 0x6db6c001b 0x4894c0018 0x252200003 0x7fffffffffffffff 0x0 k s.ls s.pz s.ws

lemma R5Support6db6c001b_valid :
    checkNodeOf rawNoR5 0x6db6c001b 0x4894c0018 0x252200003 0x7fffffffffffffff 0x0 0x0
      9 R5Support6db6c001b_lanes R5Support6db6c001b_inputs = true := by decide +kernel

def permutations : List CellSwaps := []
abbrev roles := rawNoR5
abbrev cell : Nat := 0x6db6c001b
abbrev target : Nat := 0x4894c0018
abbrev neg : Nat := 0x252200003
abbrev pairBits : Nat := 0x7fffffffffffffff
abbrev guard : Nat := 0x0
abbrev budget : Nat := 9
abbrev inputRoles := listedInputs roles cell
abbrev lanes := R5Support6db6c001b_lanes
abbrev roots := R5Support6db6c001b_roots
abbrev computed (k : Nat) (s : Bool × St) : Bool :=
  !fastReachOne inputRoles lanes cell target neg pairBits guard k s.1 s.2
abbrev refuted (s : St) : Bool :=
  !reachRootOne permutations inputRoles lanes cell target neg pairBits guard budget s
abbrev children (k : Nat) := oneKids inputRoles lanes cell pairBits guard k
def first : List (Bool × St) :=
  roots.flatMap (symmetricOneKids permutations inputRoles lanes cell pairBits guard 8)
theorem labelCheck : roots.all (fun s => !(minimumRoot permutations s && isGoalW target s.ws)) = true :=
  by decide +kernel
theorem certifyRoot (allChecked : first.all (computed 8) = true) : roots.all refuted = true :=
  expandSymmetricOne permutations inputRoles lanes 0x6db6c001b 0x4894c0018 0x252200003 0x7fffffffffffffff 0x0 6 roots labelCheck allChecked
theorem legalSymmetries :
    ∀ sw ∈ permutations, ∃ sym : MaskSymmetry cell target (avMOf roles cell), sym.swaps = sw := by
  intro sw hp
  simp only [permutations, List.mem_cons, List.not_mem_nil, or_false] at hp

theorem conclude
    (validCuts : ∀ p ∈ lanes, SubRefuteOneOf roles p.1 (p.2-1))
    (checked : roots.all refuted = true) : SubRefuteOneOf roles cell budget :=
  prove_submat_one_symmetric R5Support6db6c001b_valid validCuts legalSymmetries checked

end PEqualNP.Lease125030FastLower.R5Support6db6c001b
