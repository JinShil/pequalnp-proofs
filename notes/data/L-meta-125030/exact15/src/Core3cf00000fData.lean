import OneSymmetricProof

namespace PEqualNP.Lease125030FastLower.Core3cf00000f
open PEqualNP.Lease125030FastLower
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def Core3cf00000f_inputs : List W := [⟨0xf, 0x3fff, 0x3060c183, 0x3e7c, 0x3060fe7c, 0x0, 0x0, 0x0⟩, ⟨0xf000000, 0xfffc000, 0xc183060c, 0xe7cc000, 0xce7cc60c, 0x0, 0x0, 0x0⟩, ⟨0x41000001, 0x1fc000, 0x112244891, 0x1b8000, 0x1123b8891, 0x0, 0x0, 0x0⟩, ⟨0x82000002, 0x7f0000000, 0x60c18306, 0x790000000, 0x790c18306, 0x0, 0x0, 0x0⟩, ⟨0x104000004, 0x7f, 0x2850a1428, 0x57, 0x2850a1457, 0x0, 0x0, 0x0⟩, ⟨0x208000008, 0xfe03f80, 0x408102040, 0x7e01f80, 0x407f01fc0, 0x0, 0x0, 0x0⟩]
def Core3cf00000f_lanes : List (Nat × Nat) := []
abbrev Core3cf00000f_roots : List St :=
  (Core3cf00000f_inputs.sublists.filter (okRoot 0x7ffffffff 0x0 0x0 8)).map
    (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
abbrev Core3cf00000f_goal : St → Bool := fun s => !isGoalW 0x8900000c s.ws
abbrev Core3cf00000f_kids (k : Nat) : St → List St := kidsL 0x3cf00000f 0x7ffffffff 0x0 k
abbrev Core3cf00000f_check (k : Nat) (s : St) : Bool :=
  !noptF 0x3cf00000f 0x8900000c 0x346000003 0x7ffffffff 0x0 k s.ls s.pz s.ws

lemma Core3cf00000f_valid :
    checkNodeOf rawNoR5 0x3cf00000f 0x8900000c 0x346000003 0x7ffffffff 0x0 0x0
      8 Core3cf00000f_lanes Core3cf00000f_inputs = true := by decide +kernel

def permutations : List CellSwaps := [[(0,26), (1,25), (2,24), (3,27), (4,28), (5,29), (6,8), (12,14), (18,20), (30,32)]]
abbrev roles := rawNoR5
abbrev cell : Nat := 0x3cf00000f
abbrev target : Nat := 0x8900000c
abbrev neg : Nat := 0x346000003
abbrev pairBits : Nat := 0x7ffffffff
abbrev guard : Nat := 0x0
abbrev budget : Nat := 8
abbrev inputRoles := listedInputs roles cell
abbrev lanes := Core3cf00000f_lanes
abbrev roots := Core3cf00000f_roots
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
  expandSymmetricOne permutations inputRoles lanes 0x3cf00000f 0x8900000c 0x346000003 0x7ffffffff 0x0 5 roots labelCheck allChecked
theorem legalSymmetries :
    ∀ sw ∈ permutations, ∃ sym : MaskSymmetry cell target (avMOf roles cell), sym.swaps = sw := by
  intro sw hp
  simp only [permutations, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  all_goals exact ⟨⟨_, by decide +kernel, by decide +kernel, by decide +kernel⟩, rfl⟩

theorem conclude
    (validCuts : ∀ p ∈ lanes, SubRefuteOneOf roles p.1 (p.2-1))
    (checked : roots.all refuted = true) : SubRefuteOneOf roles cell budget :=
  prove_submat_one_symmetric Core3cf00000f_valid validCuts legalSymmetries checked

end PEqualNP.Lease125030FastLower.Core3cf00000f
