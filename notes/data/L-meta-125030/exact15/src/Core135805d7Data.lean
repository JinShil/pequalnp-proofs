import OneSymmetricProof

namespace PEqualNP.Lease125030FastLower.Core135805d7
open PEqualNP.Lease125030FastLower
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def Core135805d7_inputs : List W := [⟨0x17, 0x3fff, 0xc183060c183, 0x3e7c, 0xc183060fe7c, 0x0, 0x0, 0x0⟩, ⟨0x5c0, 0xfffc000, 0x3060c183060c, 0xe7cc000, 0x3060ce7cc60c, 0x0, 0x0, 0x0⟩, ⟨0x580000, 0x3fff0000000, 0x408102040810, 0x37ef0000000, 0x437ef2040810, 0x0, 0x0, 0x0⟩, ⟨0x13000000, 0x1fc0000000000, 0x183060c183060, 0x7c0000000000, 0x7f060c183060, 0x0, 0x0, 0x0⟩, ⟨0x1000041, 0x1fc0000000000, 0x142850a14285, 0x1e80000000000, 0x1e82850a14285, 0x0, 0x0, 0x0⟩, ⟨0x2080082, 0x7f01fc000, 0x891224489122, 0x5d0174000, 0x8915d4575122, 0x0, 0x0, 0x0⟩, ⟨0x100104, 0xfe0007f, 0x408102040810, 0xde0006f, 0x40810de4086f, 0x0, 0x0, 0x0⟩, ⟨0x10400410, 0x3f800003f80, 0x1224489122448, 0x1b800001b80, 0x121bc89121bc8, 0x0, 0x0, 0x0⟩]
def Core135805d7_lanes : List (Nat × Nat) := []
abbrev Core135805d7_roots : List St :=
  (Core135805d7_inputs.sublists.filter (okRoot 0x1ffffffffffff 0x0 0x0 8)).map
    (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
abbrev Core135805d7_goal : St → Bool := fun s => !isGoalW 0x1480194 s.ws
abbrev Core135805d7_kids (k : Nat) : St → List St := kidsL 0x135805d7 0x1ffffffffffff 0x0 k
abbrev Core135805d7_check (k : Nat) (s : St) : Bool :=
  !noptF 0x135805d7 0x1480194 0x12100443 0x1ffffffffffff 0x0 k s.ls s.pz s.ws

lemma Core135805d7_valid :
    checkNodeOf INP_ALL 0x135805d7 0x1480194 0x12100443 0x1ffffffffffff 0x0 0x0
      8 Core135805d7_lanes Core135805d7_inputs = true := by decide +kernel

def permutations : List CellSwaps := [[(0,6), (1,10), (2,8), (3,9), (4,7), (5,11), (13,16), (19,22), (25,28), (31,34)]]
abbrev roles := INP_ALL
abbrev cell : Nat := 0x135805d7
abbrev target : Nat := 0x1480194
abbrev neg : Nat := 0x12100443
abbrev pairBits : Nat := 0x1ffffffffffff
abbrev guard : Nat := 0x0
abbrev budget : Nat := 8
abbrev inputRoles := listedInputs roles cell
abbrev lanes := Core135805d7_lanes
abbrev roots := Core135805d7_roots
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
  expandSymmetricOne permutations inputRoles lanes 0x135805d7 0x1480194 0x12100443 0x1ffffffffffff 0x0 5 roots labelCheck allChecked
theorem legalSymmetries :
    ∀ sw ∈ permutations, ∃ sym : MaskSymmetry cell target (avMOf roles cell), sym.swaps = sw := by
  intro sw hp
  simp only [permutations, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  all_goals exact ⟨⟨_, by decide +kernel, by decide +kernel, by decide +kernel⟩, rfl⟩

theorem conclude
    (validCuts : ∀ p ∈ lanes, SubRefuteOneOf roles p.1 (p.2-1))
    (checked : roots.all refuted = true) : SubRefuteOneOf roles cell budget :=
  prove_submat_one_symmetric Core135805d7_valid validCuts legalSymmetries checked

end PEqualNP.Lease125030FastLower.Core135805d7
