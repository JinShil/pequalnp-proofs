import OneSymmetricProof

namespace PEqualNP.Lease125030FastLower.R5Supporte79e40039
open PEqualNP.Lease125030FastLower
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def R5Supporte79e40039_inputs : List W := [⟨0x39, 0x1fffff, 0x102040810204081, 0x1fbf7e, 0x1020408103fbf7e, 0x0, 0x0, 0x0⟩, ⟨0xe40000, 0x3ffffe00000, 0x204081020408102, 0x3efdfa00000, 0x2040befdfa08102, 0x0, 0x0, 0x0⟩, ⟨0x39000000, 0xfffc0000000000, 0xc183060c183060c, 0xe7cc0000000000, 0xce7cc60c183060c, 0x0, 0x0, 0x0⟩, ⟨0x41040001, 0x1fc000fe00000, 0x1122448912244891, 0x1b8000dc00000, 0x1123b8891dc44891, 0x0, 0x0, 0x0⟩, ⟨0x208200008, 0xfe00000000007f, 0x2244891224489122, 0xba00000000005d, 0x22ba89122448915d, 0x0, 0x0, 0x0⟩, ⟨0x410400010, 0x7f000007f0003f80, 0x408102040810204, 0x7b000007b0003d80, 0x7b081027b0813d84, 0x0, 0x0, 0x0⟩, ⟨0x820800020, 0x3f8001fc000, 0x4891224489122448, 0x1b8000dc000, 0x489121bc890de448, 0x0, 0x0, 0x0⟩]
def R5Supporte79e40039_lanes : List (Nat × Nat) := []
abbrev R5Supporte79e40039_roots : List St :=
  (R5Supporte79e40039_inputs.sublists.filter (okRoot 0x7fffffffffffffff 0x0 0x0 9)).map
    (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
abbrev R5Supporte79e40039_goal : St → Bool := fun s => !isGoalW 0x409c40038 s.ws
abbrev R5Supporte79e40039_kids (k : Nat) : St → List St := kidsL 0xe79e40039 0x7fffffffffffffff 0x0 k
abbrev R5Supporte79e40039_check (k : Nat) (s : St) : Bool :=
  !noptF 0xe79e40039 0x409c40038 0xa70200001 0x7fffffffffffffff 0x0 k s.ls s.pz s.ws

lemma R5Supporte79e40039_valid :
    checkNodeOf rawNoR5 0xe79e40039 0x409c40038 0xa70200001 0x7fffffffffffffff 0x0 0x0
      9 R5Supporte79e40039_lanes R5Supporte79e40039_inputs = true := by decide +kernel

def permutations : List CellSwaps := [[(0,21), (1,19), (2,20), (3,18), (4,22), (5,23), (6,9), (12,15), (24,27), (30,33)]]
abbrev roles := rawNoR5
abbrev cell : Nat := 0xe79e40039
abbrev target : Nat := 0x409c40038
abbrev neg : Nat := 0xa70200001
abbrev pairBits : Nat := 0x7fffffffffffffff
abbrev guard : Nat := 0x0
abbrev budget : Nat := 9
abbrev inputRoles := listedInputs roles cell
abbrev lanes := R5Supporte79e40039_lanes
abbrev roots := R5Supporte79e40039_roots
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
  expandSymmetricOne permutations inputRoles lanes 0xe79e40039 0x409c40038 0xa70200001 0x7fffffffffffffff 0x0 6 roots labelCheck allChecked
theorem legalSymmetries :
    ∀ sw ∈ permutations, ∃ sym : MaskSymmetry cell target (avMOf roles cell), sym.swaps = sw := by
  intro sw hp
  simp only [permutations, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  all_goals exact ⟨⟨_, by decide +kernel, by decide +kernel, by decide +kernel⟩, rfl⟩

theorem conclude
    (validCuts : ∀ p ∈ lanes, SubRefuteOneOf roles p.1 (p.2-1))
    (checked : roots.all refuted = true) : SubRefuteOneOf roles cell budget :=
  prove_submat_one_symmetric R5Supporte79e40039_valid validCuts legalSymmetries checked

end PEqualNP.Lease125030FastLower.R5Supporte79e40039
