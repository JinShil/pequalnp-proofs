import OneSymmetricProof

namespace PEqualNP.Lease125030FastLower.Cored3403cf
open PEqualNP.Lease125030FastLower
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def Cored3403cf_inputs : List W := [⟨0xf, 0x3fff, 0xc183060c183, 0x3e7c, 0xc183060fe7c, 0x0, 0x0, 0x0⟩, ⟨0x3c0, 0xfffc000, 0x3060c183060c, 0xe7cc000, 0x3060ce7cc60c, 0x0, 0x0, 0x0⟩, ⟨0x340000, 0x7f0000000, 0xc183060c1830, 0x4f0000000, 0xc184f60c1830, 0x0, 0x0, 0x0⟩, ⟨0xd000000, 0x1fff800000000, 0x1020408102040, 0xfdf800000000, 0xfdfc08102040, 0x0, 0x0, 0x0⟩, ⟨0x1040041, 0x3fff0000000, 0x142850a14285, 0x3d7a0000000, 0x17d7a0a14285, 0x0, 0x0, 0x0⟩, ⟨0x82, 0x1fc000, 0x81020408102, 0x1f4000, 0x810205f4102, 0x0, 0x0, 0x0⟩, ⟨0x4100104, 0xfe0007f, 0x142850a142850, 0x5e0002f, 0x1428505f4282f, 0x0, 0x0, 0x0⟩, ⟨0x8200208, 0x1fc0000003f80, 0xa142850a1428, 0x15c0000002b80, 0x15d42850a2ba8, 0x0, 0x0, 0x0⟩]
def Cored3403cf_lanes : List (Nat × Nat) := []
abbrev Cored3403cf_roots : List St :=
  (Cored3403cf_inputs.sublists.filter (okRoot 0x1ffffffffffff 0x0 0x0 8)).map
    (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
abbrev Cored3403cf_goal : St → Bool := fun s => !isGoalW 0x904018c s.ws
abbrev Cored3403cf_kids (k : Nat) : St → List St := kidsL 0xd3403cf 0x1ffffffffffff 0x0 k
abbrev Cored3403cf_check (k : Nat) (s : St) : Bool :=
  !noptF 0xd3403cf 0x904018c 0x4300243 0x1ffffffffffff 0x0 k s.ls s.pz s.ws

lemma Cored3403cf_valid :
    checkNodeOf INP_ALL 0xd3403cf 0x904018c 0x4300243 0x1ffffffffffff 0x0 0x0
      8 Cored3403cf_lanes Cored3403cf_inputs = true := by decide +kernel

def permutations : List CellSwaps := []
abbrev roles := INP_ALL
abbrev cell : Nat := 0xd3403cf
abbrev target : Nat := 0x904018c
abbrev neg : Nat := 0x4300243
abbrev pairBits : Nat := 0x1ffffffffffff
abbrev guard : Nat := 0x0
abbrev budget : Nat := 8
abbrev inputRoles := listedInputs roles cell
abbrev lanes := Cored3403cf_lanes
abbrev roots := Cored3403cf_roots
abbrev computed (k : Nat) (s : Bool × St) : Bool :=
  !fastReachOne inputRoles lanes cell target neg pairBits guard k s.1 s.2
abbrev refuted (s : St) : Bool :=
  !reachRootOne permutations inputRoles lanes cell target neg pairBits guard budget s
abbrev children (k : Nat) := oneKids inputRoles lanes cell pairBits guard k
def first : List (Bool × St) :=
  roots.flatMap (symmetricOneKids permutations inputRoles lanes cell pairBits guard 7)
theorem labelCheck : roots.all (fun s => !(minimumRoot permutations s && isGoalW target s.ws)) = true :=
  by decide +kernel
theorem certifyRoot (allChecked : first.all (computed 7) = true) : roots.all refuted = true :=
  expandSymmetricOne permutations inputRoles lanes 0xd3403cf 0x904018c 0x4300243 0x1ffffffffffff 0x0 5 roots labelCheck allChecked
theorem legalSymmetries :
    ∀ sw ∈ permutations, ∃ sym : MaskSymmetry cell target (avMOf roles cell), sym.swaps = sw := by
  intro sw hp
  simp only [permutations, List.mem_cons, List.not_mem_nil, or_false] at hp

theorem conclude
    (validCuts : ∀ p ∈ lanes, SubRefuteOneOf roles p.1 (p.2-1))
    (checked : roots.all refuted = true) : SubRefuteOneOf roles cell budget :=
  prove_submat_one_symmetric Cored3403cf_valid validCuts legalSymmetries checked

end PEqualNP.Lease125030FastLower.Cored3403cf
