import OneSymmetricProof

namespace PEqualNP.Lease125030FastLower.Diagonal11
open PEqualNP.Lease125030FastLower
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def Diagonal11_inputs : List W := [⟨0x17, 0xffff, (Nat.lor (Nat.shiftLeft 0x3030303 64) 0x303030303030303), 0xfcfc, (Nat.lor (Nat.shiftLeft 0x3030303 64) 0x30303030303fcfc), 0x0, 0x0, 0x0⟩, ⟨0x5c0, 0xffff0000, (Nat.lor (Nat.shiftLeft 0xc0c0c0c 64) 0xc0c0c0c0c0c0c0c), 0xf3f30000, (Nat.lor (Nat.shiftLeft 0xc0c0c0c 64) 0xc0c0c0cf3f30c0c), 0x0, 0x0, 0x0⟩, ⟨0x5c0000, (Nat.lor (Nat.shiftLeft 0xffffff 64) 0x0), (Nat.lor (Nat.shiftLeft 0x10101010 64) 0x1010101010101010), (Nat.lor (Nat.shiftLeft 0xefefef 64) 0x0), (Nat.lor (Nat.shiftLeft 0x10efefef 64) 0x1010101010101010), 0x0, 0x0, 0x0⟩, ⟨0x17000000, (Nat.lor (Nat.shiftLeft 0xff000000 64) 0x0), (Nat.lor (Nat.shiftLeft 0xe0e0e0e0 64) 0xe0e0e0e0e0e0e0e0), (Nat.lor (Nat.shiftLeft 0x1f000000 64) 0x0), (Nat.lor (Nat.shiftLeft 0x1fe0e0e0 64) 0xe0e0e0e0e0e0e0e0), 0x0, 0x0, 0x0⟩, ⟨0x1041041, (Nat.lor (Nat.shiftLeft 0xff0000ff 64) 0xff00000000), (Nat.lor (Nat.shiftLeft 0x5050505 64) 0x505050505050505), (Nat.lor (Nat.shiftLeft 0xfa0000fa 64) 0xfa00000000), (Nat.lor (Nat.shiftLeft 0xfa0505fa 64) 0x50505fa05050505), 0x0, 0x0, 0x0⟩, ⟨0x2082082, (Nat.lor (Nat.shiftLeft 0xff00 64) 0xff0000ff0000), (Nat.lor (Nat.shiftLeft 0x22222222 64) 0x2222222222222222), (Nat.lor (Nat.shiftLeft 0xdd00 64) 0xdd0000dd0000), (Nat.lor (Nat.shiftLeft 0x2222dd22 64) 0x2222dd2222dd2222), 0x0, 0x0, 0x0⟩, ⟨0x4104104, 0xff0000ff0000ff, (Nat.lor (Nat.shiftLeft 0x50505050 64) 0x5050505050505050), 0xaf0000af0000af, (Nat.lor (Nat.shiftLeft 0x50505050 64) 0x50af5050af5050af), 0x0, 0x0, 0x0⟩, ⟨0x10410410, (Nat.lor (Nat.shiftLeft 0xff0000 64) 0xff0000000000ff00), (Nat.lor (Nat.shiftLeft 0x88888888 64) 0x8888888888888888), (Nat.lor (Nat.shiftLeft 0x770000 64) 0x7700000000007700), (Nat.lor (Nat.shiftLeft 0x88778888 64) 0x7788888888887788), 0x0, 0x0, 0x0⟩]
def Diagonal11_lanes : List (Nat × Nat) := [(0x175c05d7, 10), (0x175805d6, 9), (0x135805d7, 9)]
abbrev Diagonal11_roots : List St :=
  (Diagonal11_inputs.sublists.filter (okRoot (Nat.lor (Nat.shiftLeft 0xffffffff 64) 0xffffffffffffffff) 0x20820 0x21860 10)).map
    (fun l => ⟨0, Nat.sub 0x21860 (sumC l), l⟩)
abbrev Diagonal11_goal : St → Bool := fun s => !isGoalW 0x14d7194 s.ws
abbrev Diagonal11_kids (k : Nat) : St → List St := kidsL 0x175d75d7 (Nat.lor (Nat.shiftLeft 0xffffffff 64) 0xffffffffffffffff) 0x20820 k
abbrev Diagonal11_check (k : Nat) (s : St) : Bool :=
  !noptF 0x175d75d7 0x14d7194 0x16100443 (Nat.lor (Nat.shiftLeft 0xffffffff 64) 0xffffffffffffffff) 0x20820 k s.ls s.pz s.ws

lemma Diagonal11_valid :
    checkNodeOf rawNoR2 0x175d75d7 0x14d7194 0x16100443 (Nat.lor (Nat.shiftLeft 0xffffffff 64) 0xffffffffffffffff) 0x20820 0x21860
      10 Diagonal11_lanes Diagonal11_inputs = true := by decide +kernel

def permutations : List CellSwaps := [[(0,6), (1,10), (2,8), (3,9), (4,7), (5,11), (13,16), (19,22), (25,28), (31,34)]]
abbrev roles := rawNoR2
abbrev cell : Nat := 0x175d75d7
abbrev target : Nat := 0x14d7194
abbrev neg : Nat := 0x16100443
abbrev pairBits : Nat := (Nat.lor (Nat.shiftLeft 0xffffffff 64) 0xffffffffffffffff)
abbrev guard : Nat := 0x20820
abbrev budget : Nat := 10
abbrev inputRoles := listedInputs roles cell
abbrev lanes := Diagonal11_lanes
abbrev roots := Diagonal11_roots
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
  expandSymmetricOne permutations inputRoles lanes 0x175d75d7 0x14d7194 0x16100443 (Nat.lor (Nat.shiftLeft 0xffffffff 64) 0xffffffffffffffff) 0x20820 7 roots labelCheck allChecked
theorem legalSymmetries :
    ∀ sw ∈ permutations, ∃ sym : MaskSymmetry cell target (avMOf roles cell), sym.swaps = sw := by
  intro sw hp
  simp only [permutations, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  all_goals exact ⟨⟨_, by decide +kernel, by decide +kernel, by decide +kernel⟩, rfl⟩

theorem conclude
    (validCuts : ∀ p ∈ lanes, SubRefuteOneOf roles p.1 (p.2-1))
    (checked : roots.all refuted = true) : SubRefuteOneOf roles cell budget :=
  prove_submat_one_symmetric Diagonal11_valid validCuts legalSymmetries checked

end PEqualNP.Lease125030FastLower.Diagonal11
