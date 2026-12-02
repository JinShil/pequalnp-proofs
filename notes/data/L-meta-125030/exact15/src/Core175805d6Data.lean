import OneSymmetricProof

namespace PEqualNP.Lease125030FastLower.Core175805d6
open PEqualNP.Lease125030FastLower
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def Core175805d6_inputs : List W := [⟨0x16, 0x3fff, 0x40810204081, 0x3f7e, 0x40810207f7e, 0x0, 0x0, 0x0⟩, ⟨0x5c0, 0xfffc000, 0x183060c18306, 0xf3e4000, 0x18306f3e4306, 0x0, 0x0, 0x0⟩, ⟨0x580000, 0x3fff0000000, 0x204081020408, 0x3bf70000000, 0x23bf71020408, 0x0, 0x0, 0x0⟩, ⟨0x17000000, 0x1fc0000000000, 0x1c3870e1c3870, 0x3c0000000000, 0x3f870e1c3870, 0x0, 0x0, 0x0⟩, ⟨0x1000040, 0x1fc0000000000, 0x81020408102, 0x1f40000000000, 0x1f41020408102, 0x0, 0x0, 0x0⟩, ⟨0x2080082, 0x7f01fc000, 0x448912244891, 0x6e01b8000, 0x448ee23b8891, 0x0, 0x0, 0x0⟩, ⟨0x4100104, 0xfe0007f, 0xa142850a1428, 0xae00057, 0xa1428aea1457, 0x0, 0x0, 0x0⟩, ⟨0x10400410, 0x3f800003f80, 0x1122448912244, 0x1d800001d80, 0x111dc48911dc4, 0x0, 0x0, 0x0⟩]
def Core175805d6_lanes : List (Nat × Nat) := []
abbrev Core175805d6_roots : List St :=
  (Core175805d6_inputs.sublists.filter (okRoot 0x1ffffffffffff 0x0 0x0 8)).map
    (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
abbrev Core175805d6_goal : St → Bool := fun s => !isGoalW 0x1480194 s.ws
abbrev Core175805d6_kids (k : Nat) : St → List St := kidsL 0x175805d6 0x1ffffffffffff 0x0 k
abbrev Core175805d6_check (k : Nat) (s : St) : Bool :=
  !noptF 0x175805d6 0x1480194 0x16100442 0x1ffffffffffff 0x0 k s.ls s.pz s.ws

lemma Core175805d6_valid :
    checkNodeOf INP_ALL 0x175805d6 0x1480194 0x16100442 0x1ffffffffffff 0x0 0x0
      8 Core175805d6_lanes Core175805d6_inputs = true := by decide +kernel

def permutations : List CellSwaps := [[(0,18), (1,20), (2,19), (3,21), (4,22), (5,23), (7,8), (13,14), (25,26), (31,32)]]
abbrev roles := INP_ALL
abbrev cell : Nat := 0x175805d6
abbrev target : Nat := 0x1480194
abbrev neg : Nat := 0x16100442
abbrev pairBits : Nat := 0x1ffffffffffff
abbrev guard : Nat := 0x0
abbrev budget : Nat := 8
abbrev inputRoles := listedInputs roles cell
abbrev lanes := Core175805d6_lanes
abbrev roots := Core175805d6_roots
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
  expandSymmetricOne permutations inputRoles lanes 0x175805d6 0x1480194 0x16100442 0x1ffffffffffff 0x0 5 roots labelCheck allChecked
theorem legalSymmetries :
    ∀ sw ∈ permutations, ∃ sym : MaskSymmetry cell target (avMOf roles cell), sym.swaps = sw := by
  intro sw hp
  simp only [permutations, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  all_goals exact ⟨⟨_, by decide +kernel, by decide +kernel, by decide +kernel⟩, rfl⟩

theorem conclude
    (validCuts : ∀ p ∈ lanes, SubRefuteOneOf roles p.1 (p.2-1))
    (checked : roots.all refuted = true) : SubRefuteOneOf roles cell budget :=
  prove_submat_one_symmetric Core175805d6_valid validCuts legalSymmetries checked

end PEqualNP.Lease125030FastLower.Core175805d6
