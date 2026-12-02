import OneSymmetricProof

namespace PEqualNP.Lease125030FastLower.PlainOne
open PEqualNP.Lease125030FastLower
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def PlainOne_inputs : List W := [⟨0x1f, 0x3fffffff, (Nat.lor (Nat.shiftLeft 0xc0300c0 64) 0x300c0300c0300c03), 0x3fcff3fc, (Nat.lor (Nat.shiftLeft 0xc0300c0 64) 0x300c0300ffcff3fc), 0x0, 0x0, 0x0⟩, ⟨0x7c0, 0x3ffffc0000000, (Nat.lor (Nat.shiftLeft 0x701c0701 64) 0xc0701c0701c0701c), 0x3e3f8c0000000, (Nat.lor (Nat.shiftLeft 0x701c0701 64) 0xc073e3f8c1c0701c), 0x0, 0x0, 0x0⟩, ⟨0x7c0000, (Nat.lor (Nat.shiftLeft 0xffff 64) 0xfffc000000000000), (Nat.lor (Nat.shiftLeft 0x180601806 64) 0x180601806018060), (Nat.lor (Nat.shiftLeft 0xe7f9 64) 0xfe7c000000000000), (Nat.lor (Nat.shiftLeft 0x18060e7f9 64) 0xfe7c601806018060), 0x0, 0x0, 0x0⟩, ⟨0x1f000000, (Nat.lor (Nat.shiftLeft 0xfffff0000 64) 0x0), (Nat.lor (Nat.shiftLeft 0xe0380e038 64) 0xe0380e0380e0380), (Nat.lor (Nat.shiftLeft 0x1fc7f0000 64) 0x0), (Nat.lor (Nat.shiftLeft 0x1fc7fe038 64) 0xe0380e0380e0380), 0x0, 0x0, 0x0⟩, ⟨0x1040041, (Nat.lor (Nat.shiftLeft 0x3ff0000 64) 0xffc000000000000), (Nat.lor (Nat.shiftLeft 0x14050140 64) 0x5014050140501405), (Nat.lor (Nat.shiftLeft 0x3fa0000 64) 0xfe8000000000000), (Nat.lor (Nat.shiftLeft 0x17fa0140 64) 0x5fe8050140501405), 0x1, 0x0, 0x1⟩, ⟨0x2080082, (Nat.lor (Nat.shiftLeft 0x3f 64) 0xf00000ffc0000000), (Nat.lor (Nat.shiftLeft 0x208822088 64) 0x2208822088220882), (Nat.lor (Nat.shiftLeft 0x37 64) 0xd00000df40000000), (Nat.lor (Nat.shiftLeft 0x2088220b7 64) 0xd20882df48220882), 0x40, 0x0, 0x40⟩, ⟨0x4100104, 0x3ff00000003ff, (Nat.lor (Nat.shiftLeft 0x481204812 64) 0x481204812048120), 0x2df00000002df, (Nat.lor (Nat.shiftLeft 0x481204812 64) 0x482df48120482df), 0x1000, 0x0, 0x1000⟩, ⟨0x8200208, (Nat.lor (Nat.shiftLeft 0xffc000000 64) 0xffc00), (Nat.lor (Nat.shiftLeft 0x120481204 64) 0x8120481204812048), (Nat.lor (Nat.shiftLeft 0xedc000000 64) 0xedc00), (Nat.lor (Nat.shiftLeft 0xedc481204 64) 0x81204812048edc48), 0x40000, 0x0, 0x40000⟩, ⟨0x10400410, (Nat.lor (Nat.shiftLeft 0xffc0 64) 0x3ff00000), (Nat.lor (Nat.shiftLeft 0x842108421 64) 0x842108421084210), (Nat.lor (Nat.shiftLeft 0x7bc0 64) 0x1ef00000), (Nat.lor (Nat.shiftLeft 0x842107be1 64) 0x84210841ef84210), 0x1000000, 0x0, 0x1000000⟩]
def PlainOne_lanes : List (Nat × Nat) := [(0x1e78079e, 10), (0x1d74075d, 10), (0x1b6c06db, 10), (0x175c05d7, 10), (0xf3c03cf, 10)]
abbrev PlainOne_roots : List St :=
  (PlainOne_inputs.sublists.filter (okRoot (Nat.lor (Nat.shiftLeft 0xfffffffff 64) 0xffffffffffffffff) 0x20820820 0x21861861 11)).map
    (fun l => ⟨0, Nat.sub 0x21861861 (sumC l), l⟩)
abbrev PlainOne_goal : St → Bool := fun s => !isGoalW 0x94c019c s.ws
abbrev PlainOne_kids (k : Nat) : St → List St := kidsL 0x1f7c07df (Nat.lor (Nat.shiftLeft 0xfffffffff 64) 0xffffffffffffffff) 0x20820820 k
abbrev PlainOne_check (k : Nat) (s : St) : Bool :=
  !noptF 0x1f7c07df 0x94c019c 0x16300643 (Nat.lor (Nat.shiftLeft 0xfffffffff 64) 0xffffffffffffffff) 0x20820820 k s.ls s.pz s.ws

lemma PlainOne_valid :
    checkNodeOf INP_ALL 0x1f7c07df 0x94c019c 0x16300643 (Nat.lor (Nat.shiftLeft 0xfffffffff 64) 0xffffffffffffffff) 0x20820820 0x21861861
      11 PlainOne_lanes PlainOne_inputs = true := by decide +kernel

def permutations : List CellSwaps := [[(0,1), (2,3), (6,25), (7,24), (8,27), (9,26), (10,28), (11,29), (12,13), (14,15), (18,19), (20,21), (30,31), (32,33)], [(0,21), (1,20), (2,19), (3,18), (4,22), (5,23), (6,9), (7,8), (12,15), (13,14), (24,27), (25,26), (30,33), (31,32)], [(0,20), (1,21), (2,18), (3,19), (4,22), (5,23), (6,26), (7,27), (8,24), (9,25), (10,28), (11,29), (12,14), (13,15), (30,32), (31,33)]]
abbrev roles := INP_ALL
abbrev cell : Nat := 0x1f7c07df
abbrev target : Nat := 0x94c019c
abbrev neg : Nat := 0x16300643
abbrev pairBits : Nat := (Nat.lor (Nat.shiftLeft 0xfffffffff 64) 0xffffffffffffffff)
abbrev guard : Nat := 0x20820820
abbrev budget : Nat := 11
abbrev inputRoles := listedInputs roles cell
abbrev lanes := PlainOne_lanes
abbrev roots := PlainOne_roots
abbrev computed (k : Nat) (s : Bool × St) : Bool :=
  !fastReachOne inputRoles lanes cell target neg pairBits guard k s.1 s.2
abbrev refuted (s : St) : Bool :=
  !reachRootOne permutations inputRoles lanes cell target neg pairBits guard budget s
abbrev children (k : Nat) := oneKids inputRoles lanes cell pairBits guard k
def first : List (Bool × St) :=
  roots.flatMap (symmetricOneKids permutations inputRoles lanes cell pairBits guard 10)
theorem labelCheck : roots.all (fun s => !(minimumRoot permutations s && isGoalW target s.ws)) = true :=
  by decide +kernel
theorem certifyRoot (allChecked : first.all (computed 10) = true) : roots.all refuted = true :=
  expandSymmetricOne permutations inputRoles lanes 0x1f7c07df 0x94c019c 0x16300643 (Nat.lor (Nat.shiftLeft 0xfffffffff 64) 0xffffffffffffffff) 0x20820820 8 roots labelCheck allChecked
theorem legalSymmetries :
    ∀ sw ∈ permutations, ∃ sym : MaskSymmetry cell target (avMOf roles cell), sym.swaps = sw := by
  intro sw hp
  simp only [permutations, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  all_goals exact ⟨⟨_, by decide +kernel, by decide +kernel, by decide +kernel⟩, rfl⟩

theorem conclude
    (validCuts : ∀ p ∈ lanes, SubRefuteOneOf roles p.1 (p.2-1))
    (checked : roots.all refuted = true) : SubRefuteOneOf roles cell budget :=
  prove_submat_one_symmetric PlainOne_valid validCuts legalSymmetries checked

end PEqualNP.Lease125030FastLower.PlainOne
