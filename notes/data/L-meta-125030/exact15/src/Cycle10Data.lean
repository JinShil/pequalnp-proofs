import OneSymmetricProof

namespace PEqualNP.Lease125030FastLower.Cycle10
open PEqualNP.Lease125030FastLower
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def Cycle10_inputs : List W := [⟨0xf, 0xffff, 0x303030303030303, 0xfcfc, 0x30303030303fcfc, 0x0, 0x0, 0x0⟩, ⟨0x3c0, 0xffff0000, 0xc0c0c0c0c0c0c0c, 0xf3f30000, 0xc0c0c0cf3f30c0c, 0x0, 0x0, 0x0⟩, ⟨0x3c0000, 0xffff00000000, 0x3030303030303030, 0xcfcf00000000, 0x3030cfcf30303030, 0x0, 0x0, 0x0⟩, ⟨0xf000000, 0xffff000000000000, 0xc0c0c0c0c0c0c0c0, 0x3f3f000000000000, 0x3f3fc0c0c0c0c0c0, 0x0, 0x0, 0x0⟩, ⟨0x1040041, 0xff00ff00000000, 0x505050505050505, 0xfa00fa00000000, 0x5fa05fa05050505, 0x0, 0x0, 0x0⟩, ⟨0x2080082, 0xff0000ff0000, 0x4242424242424242, 0xbd0000bd0000, 0x4242bd4242bd4242, 0x0, 0x0, 0x0⟩, ⟨0x4100104, 0xff0000ff, 0x9090909090909090, 0x6f00006f, 0x909090906f90906f, 0x0, 0x0, 0x0⟩, ⟨0x8200208, 0xff0000000000ff00, 0x2828282828282828, 0xd70000000000d700, 0xd72828282828d728, 0x0, 0x0, 0x0⟩]
def Cycle10_lanes : List (Nat × Nat) := [(0xd3403cf, 9), (0xb3c03cb, 9)]
abbrev Cycle10_roots : List St :=
  (Cycle10_inputs.sublists.filter (okRoot 0xffffffffffffffff 0x820 0x820 9)).map
    (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
abbrev Cycle10_goal : St → Bool := fun s => !isGoalW 0x90c018c s.ws
abbrev Cycle10_kids (k : Nat) : St → List St := kidsL 0xf3c03cf 0xffffffffffffffff 0x820 k
abbrev Cycle10_check (k : Nat) (s : St) : Bool :=
  !noptF 0xf3c03cf 0x90c018c 0x6300243 0xffffffffffffffff 0x820 k s.ls s.pz s.ws

lemma Cycle10_valid :
    checkNodeOf INP_ALL 0xf3c03cf 0x90c018c 0x6300243 0xffffffffffffffff 0x820 0x820
      9 Cycle10_lanes Cycle10_inputs = true := by decide +kernel

def permutations : List CellSwaps := [[(0,1), (2,3), (6,25), (7,24), (8,27), (9,26), (10,28), (11,29), (12,13), (14,15), (18,19), (20,21), (30,31), (32,33)], [(0,6), (1,9), (2,8), (3,7), (4,10), (5,11), (13,15), (18,24), (19,27), (20,26), (21,25), (22,28), (23,29), (31,33)], [(0,9), (0,20), (0,25), (1,6), (1,21), (1,26), (2,7), (2,18), (2,27), (3,8), (3,19), (3,24), (4,10), (4,22), (4,28), (5,11), (5,23), (5,29), (12,15), (12,14), (12,13), (30,33), (30,32), (30,31)], [(0,21), (1,20), (2,19), (3,18), (4,22), (5,23), (6,9), (7,8), (12,15), (13,14), (24,27), (25,26), (30,33), (31,32)], [(0,20), (1,21), (2,18), (3,19), (4,22), (5,23), (6,26), (7,27), (8,24), (9,25), (10,28), (11,29), (12,14), (13,15), (30,32), (31,33)], [(0,25), (0,20), (0,9), (1,26), (1,21), (1,6), (2,27), (2,18), (2,7), (3,24), (3,19), (3,8), (4,28), (4,22), (4,10), (5,29), (5,23), (5,11), (12,13), (12,14), (12,15), (30,31), (30,32), (30,33)], [(0,26), (1,25), (2,24), (3,27), (4,28), (5,29), (6,20), (7,19), (8,18), (9,21), (10,22), (11,23), (12,14), (30,32)]]
abbrev roles := INP_ALL
abbrev cell : Nat := 0xf3c03cf
abbrev target : Nat := 0x90c018c
abbrev neg : Nat := 0x6300243
abbrev pairBits : Nat := 0xffffffffffffffff
abbrev guard : Nat := 0x820
abbrev budget : Nat := 9
abbrev inputRoles := listedInputs roles cell
abbrev lanes := Cycle10_lanes
abbrev roots := Cycle10_roots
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
  expandSymmetricOne permutations inputRoles lanes 0xf3c03cf 0x90c018c 0x6300243 0xffffffffffffffff 0x820 6 roots labelCheck allChecked
theorem legalSymmetries :
    ∀ sw ∈ permutations, ∃ sym : MaskSymmetry cell target (avMOf roles cell), sym.swaps = sw := by
  intro sw hp
  simp only [permutations, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨⟨_, by decide +kernel, by decide +kernel, by decide +kernel⟩, rfl⟩

theorem conclude
    (validCuts : ∀ p ∈ lanes, SubRefuteOneOf roles p.1 (p.2-1))
    (checked : roots.all refuted = true) : SubRefuteOneOf roles cell budget :=
  prove_submat_one_symmetric Cycle10_valid validCuts legalSymmetries checked

end PEqualNP.Lease125030FastLower.Cycle10
