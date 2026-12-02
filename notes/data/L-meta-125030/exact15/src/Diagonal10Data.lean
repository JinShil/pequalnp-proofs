import OneSymmetricProof

namespace PEqualNP.Lease125030FastLower.Diagonal10
open PEqualNP.Lease125030FastLower
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def Diagonal10_inputs : List W := [⟨0x17, 0xffff, 0x303030303030303, 0xfcfc, 0x30303030303fcfc, 0x0, 0x0, 0x0⟩, ⟨0x5c0, 0xffff0000, 0xc0c0c0c0c0c0c0c, 0xf3f30000, 0xc0c0c0cf3f30c0c, 0x0, 0x0, 0x0⟩, ⟨0x5c0000, 0xffffff00000000, 0x1010101010101010, 0xefefef00000000, 0x10efefef10101010, 0x0, 0x0, 0x0⟩, ⟨0x17000000, 0xff00000000000000, 0xe0e0e0e0e0e0e0e0, 0x1f00000000000000, 0x1fe0e0e0e0e0e0e0, 0x0, 0x0, 0x0⟩, ⟨0x1040041, 0xff0000ff00000000, 0x505050505050505, 0xfa0000fa00000000, 0xfa0505fa05050505, 0x0, 0x0, 0x0⟩, ⟨0x2080082, 0xff0000ff0000, 0x2222222222222222, 0xdd0000dd0000, 0x2222dd2222dd2222, 0x0, 0x0, 0x0⟩, ⟨0x4100104, 0xff0000ff, 0x5050505050505050, 0xaf0000af, 0x50505050af5050af, 0x0, 0x0, 0x0⟩, ⟨0x10400410, 0xff00000000ff00, 0x8888888888888888, 0x77000000007700, 0x8877888888887788, 0x0, 0x0, 0x0⟩]
def Diagonal10_lanes : List (Nat × Nat) := [(0x135805d7, 9), (0x175805d6, 9)]
abbrev Diagonal10_roots : List St :=
  (Diagonal10_inputs.sublists.filter (okRoot 0xffffffffffffffff 0x820 0x820 9)).map
    (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
abbrev Diagonal10_goal : St → Bool := fun s => !isGoalW 0x14c0194 s.ws
abbrev Diagonal10_kids (k : Nat) : St → List St := kidsL 0x175c05d7 0xffffffffffffffff 0x820 k
abbrev Diagonal10_check (k : Nat) (s : St) : Bool :=
  !noptF 0x175c05d7 0x14c0194 0x16100443 0xffffffffffffffff 0x820 k s.ls s.pz s.ws

lemma Diagonal10_valid :
    checkNodeOf INP_ALL 0x175c05d7 0x14c0194 0x16100443 0xffffffffffffffff 0x820 0x820
      9 Diagonal10_lanes Diagonal10_inputs = true := by decide +kernel

def permutations : List CellSwaps := [[(0,6), (1,10), (2,8), (3,9), (4,7), (5,11), (13,16), (19,22), (25,28), (31,34)]]
abbrev roles := INP_ALL
abbrev cell : Nat := 0x175c05d7
abbrev target : Nat := 0x14c0194
abbrev neg : Nat := 0x16100443
abbrev pairBits : Nat := 0xffffffffffffffff
abbrev guard : Nat := 0x820
abbrev budget : Nat := 9
abbrev inputRoles := listedInputs roles cell
abbrev lanes := Diagonal10_lanes
abbrev roots := Diagonal10_roots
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
  expandSymmetricOne permutations inputRoles lanes 0x175c05d7 0x14c0194 0x16100443 0xffffffffffffffff 0x820 6 roots labelCheck allChecked
theorem legalSymmetries :
    ∀ sw ∈ permutations, ∃ sym : MaskSymmetry cell target (avMOf roles cell), sym.swaps = sw := by
  intro sw hp
  simp only [permutations, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  all_goals exact ⟨⟨_, by decide +kernel, by decide +kernel, by decide +kernel⟩, rfl⟩

theorem conclude
    (validCuts : ∀ p ∈ lanes, SubRefuteOneOf roles p.1 (p.2-1))
    (checked : roots.all refuted = true) : SubRefuteOneOf roles cell budget :=
  prove_submat_one_symmetric Diagonal10_valid validCuts legalSymmetries checked

end PEqualNP.Lease125030FastLower.Diagonal10
