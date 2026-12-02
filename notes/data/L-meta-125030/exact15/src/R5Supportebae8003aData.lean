import OneSymmetricProof

namespace PEqualNP.Lease125030FastLower.R5Supportebae8003a
open PEqualNP.Lease125030FastLower
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def R5Supportebae8003a_inputs : List W := [⟨0x3a, 0x1fffff, 0x102040810204081, 0x1fbf7e, 0x1020408103fbf7e, 0x0, 0x0, 0x0⟩, ⟨0xe80000, 0x3ffffe00000, 0x204081020408102, 0x3efdfa00000, 0x2040befdfa08102, 0x0, 0x0, 0x0⟩, ⟨0x3a000000, 0x1fc0000000000, 0x1c3870e1c3870e1c, 0x18c0000000000, 0x1c398ce1c3870e1c, 0x0, 0x0, 0x0⟩, ⟨0x82080002, 0xfe00000fe00000, 0x50a142850a14285, 0xf400000f400000, 0x5f414285f414285, 0x0, 0x0, 0x0⟩, ⟨0x208200008, 0x1fc000000007f, 0x2244891224489122, 0x174000000005d, 0x224575122448915d, 0x0, 0x0, 0x0⟩, ⟨0x410400010, 0x7f000007f0003f80, 0x810204081020408, 0x7700000770003b80, 0x7710204771023b88, 0x0, 0x0, 0x0⟩, ⟨0x820800020, 0x3f8001fc000, 0x50a142850a142850, 0x178000bc000, 0x50a1417d0a0be850, 0x0, 0x0, 0x0⟩]
def R5Supportebae8003a_lanes : List (Nat × Nat) := []
abbrev R5Supportebae8003a_roots : List St :=
  (R5Supportebae8003a_inputs.sublists.filter (okRoot 0x7fffffffffffffff 0x0 0x0 9)).map
    (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
abbrev R5Supportebae8003a_goal : St → Bool := fun s => !isGoalW 0x488c80038 s.ws
abbrev R5Supportebae8003a_kids (k : Nat) : St → List St := kidsL 0xebae8003a 0x7fffffffffffffff 0x0 k
abbrev R5Supportebae8003a_check (k : Nat) (s : St) : Bool :=
  !noptF 0xebae8003a 0x488c80038 0xa32200002 0x7fffffffffffffff 0x0 k s.ls s.pz s.ws

lemma R5Supportebae8003a_valid :
    checkNodeOf rawNoR5 0xebae8003a 0x488c80038 0xa32200002 0x7fffffffffffffff 0x0 0x0
      9 R5Supportebae8003a_lanes R5Supportebae8003a_inputs = true := by decide +kernel

def permutations : List CellSwaps := []
abbrev roles := rawNoR5
abbrev cell : Nat := 0xebae8003a
abbrev target : Nat := 0x488c80038
abbrev neg : Nat := 0xa32200002
abbrev pairBits : Nat := 0x7fffffffffffffff
abbrev guard : Nat := 0x0
abbrev budget : Nat := 9
abbrev inputRoles := listedInputs roles cell
abbrev lanes := R5Supportebae8003a_lanes
abbrev roots := R5Supportebae8003a_roots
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
  expandSymmetricOne permutations inputRoles lanes 0xebae8003a 0x488c80038 0xa32200002 0x7fffffffffffffff 0x0 6 roots labelCheck allChecked
theorem legalSymmetries :
    ∀ sw ∈ permutations, ∃ sym : MaskSymmetry cell target (avMOf roles cell), sym.swaps = sw := by
  intro sw hp
  simp only [permutations, List.mem_cons, List.not_mem_nil, or_false] at hp

theorem conclude
    (validCuts : ∀ p ∈ lanes, SubRefuteOneOf roles p.1 (p.2-1))
    (checked : roots.all refuted = true) : SubRefuteOneOf roles cell budget :=
  prove_submat_one_symmetric R5Supportebae8003a_valid validCuts legalSymmetries checked

end PEqualNP.Lease125030FastLower.R5Supportebae8003a
