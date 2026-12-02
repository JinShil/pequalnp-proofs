import OneSymmetricProof

namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def FirstOmitOne_inputs : List W := [⟨0x1f, 0x3fffffff, (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x300c 64) 0x300c0300c0300c0) 64) 0x300c0300c0300c03), 0x3fcff3fc, (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x300c 64) 0x300c0300c0300c0) 64) 0x300c0300ffcff3fc), 0x0, 0x0, 0x0⟩, ⟨0x7c0, 0x3ffffc0000000, (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c070 64) 0x1c0701c0701c0701) 64) 0xc0701c0701c0701c), 0x3e3f8c0000000, (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c070 64) 0x1c0701c0701c0701) 64) 0xc073e3f8c1c0701c), 0x0, 0x0, 0x0⟩, ⟨0x7c0000, (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 64) 0xfffffff000000000) 64) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60180 64) 0x6018060180601806) 64) 0x180601806018060), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 64) 0x9fe7f9f000000000) 64) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60183 64) 0x9fe7f9f180601806) 64) 0x180601806018060), 0x0, 0x0, 0x0⟩, ⟨0x1f000000, (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ffffc 64) 0x0) 64) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x380e03 64) 0x80e0380e0380e038) 64) 0xe0380e0380e0380), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7f1fc 64) 0x0) 64) 0x0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7f1ff 64) 0x80e0380e0380e038) 64) 0xe0380e0380e0380), 0x0, 0x0, 0x0⟩, ⟨0x1041041, (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffc 64) 0x3ff000000000) 64) 0xffc000000000000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5014 64) 0x501405014050140) 64) 0x5014050140501405), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfe8 64) 0x3fa000000000) 64) 0xfe8000000000000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5fe8 64) 0x5017fa014050140) 64) 0x5fe8050140501405), 0x1000000040, 0x0, 0x1000000040⟩, ⟨0x2082082, (Nat.lor (Nat.shiftLeft 0xffc0000000003f 64) 0xf00000ffc0000000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x82208 64) 0x8220882208822088) 64) 0x2208822088220882), (Nat.lor (Nat.shiftLeft 0xdf400000000037 64) 0xd00000df40000000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x82208 64) 0x82df4822088220b7) 64) 0xd20882df48220882), 0x40000001000, 0x0, 0x40000001000⟩, ⟨0x4104104, (Nat.lor (Nat.shiftLeft 0xffc0 64) 0x3ff00000003ff), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x120481 64) 0x2048120481204812) 64) 0x481204812048120), (Nat.lor (Nat.shiftLeft 0xb7c0 64) 0x2df00000002df), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x120481 64) 0x204812048120b7d2) 64) 0x482df48120482df), 0x1000000040000, 0x0, 0x1000000040000⟩, ⟨0x8208208, (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ff000 64) 0x3ff0000) 64) 0xffc00), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x48120 64) 0x4812048120481204) 64) 0x8120481204812048), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3b7000 64) 0x3b70000) 64) 0xedc00), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3b7120 64) 0x4812048123b71204) 64) 0x81204812048edc48), 0x40000001000000, 0x0, 0x40000001000000⟩, ⟨0x10410410, (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 64) 0xff00000ffc000000) 64) 0x3ff00000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x210842 64) 0x1084210842108421) 64) 0x842108421084210), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 64) 0xef000007bc000000) 64) 0x1ef00000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x210841 64) 0xef842107be108421) 64) 0x84210841ef84210), 0x40000000, 0x0, 0x40000000⟩]
def FirstOmitOne_lanes : List (Nat × Nat) := [(0x1f7c07df, 12), (0x1e78079e, 10), (0x1d74075d, 10), (0x1b6c06db, 10), (0x175c05d7, 10), (0xf3c03cf, 10), (0x1e79e79e, 11), (0x1d75d75d, 11), (0x1b6db6db, 11), (0x175d75d7, 11)]
abbrev FirstOmitOne_roots : List St :=
  (FirstOmitOne_inputs.sublists.filter (okRoot (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fffff 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 0x820820820820820 0x8618618a28a28a0 12)).map
    (fun l => ⟨0, Nat.sub 0x8618618a28a28a0 (sumC l), l⟩)
abbrev FirstOmitOne_goal : St → Bool := fun s => !isGoalW 0x94df19c s.ws
abbrev FirstOmitOne_kids (k : Nat) : St → List St := kidsL 0x1f7df7df (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fffff 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 0x820820820820820 k
abbrev FirstOmitOne_check (k : Nat) (s : St) : Bool :=
  !noptF 0x1f7df7df 0x94df19c 0x16300643 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fffff 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 0x820820820820820 k s.ls s.pz s.ws

lemma FirstOmitOne_valid :
    checkNodeOf rawNoR2 0x1f7df7df 0x94df19c 0x16300643 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fffff 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 0x820820820820820 0x8618618a28a28a0
      12 FirstOmitOne_lanes FirstOmitOne_inputs = true := by decide +kernel

def permutations : List CellSwaps := [[(0,1), (2,3), (6,25), (7,24), (8,27), (9,26), (10,28), (11,29), (12,13), (14,15), (18,19), (20,21), (30,31), (32,33)], [(0,21), (1,20), (2,19), (3,18), (4,22), (5,23), (6,9), (7,8), (12,15), (13,14), (24,27), (25,26), (30,33), (31,32)], [(0,20), (1,21), (2,18), (3,19), (4,22), (5,23), (6,26), (7,27), (8,24), (9,25), (10,28), (11,29), (12,14), (13,15), (30,32), (31,33)]]
abbrev roles := rawNoR2
abbrev cell : Nat := 0x1f7df7df
abbrev target : Nat := 0x94df19c
abbrev neg : Nat := 0x16300643
abbrev pairBits : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fffff 64) 0xffffffffffffffff) 64) 0xffffffffffffffff)
abbrev guard : Nat := 0x820820820820820
abbrev budget : Nat := 12
abbrev inputRoles := listedInputs roles cell
abbrev lanes := FirstOmitOne_lanes
abbrev roots := FirstOmitOne_roots
abbrev computed (k : Nat) (s : Bool × St) : Bool :=
  !fastReachOne inputRoles lanes cell target neg pairBits guard k s.1 s.2
abbrev refuted (s : St) : Bool :=
  !reachRootOne permutations inputRoles lanes cell target neg pairBits guard budget s
abbrev children (k : Nat) := oneKids inputRoles lanes cell pairBits guard k
def first : List (Bool × St) :=
  roots.flatMap (symmetricOneKids permutations inputRoles lanes cell pairBits guard 11)
theorem labelCheck : roots.all (fun s => !(minimumRoot permutations s && isGoalW target s.ws)) = true :=
  by decide +kernel
theorem certifyRoot (allChecked : first.all (computed 11) = true) : roots.all refuted = true :=
  expandSymmetricOne permutations inputRoles lanes 0x1f7df7df 0x94df19c 0x16300643 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fffff 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 0x820820820820820 9 roots labelCheck allChecked
theorem legalSymmetries :
    ∀ sw ∈ permutations, ∃ sym : MaskSymmetry cell target (avMOf roles cell), sym.swaps = sw := by
  intro sw hp
  simp only [permutations, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  all_goals exact ⟨⟨_, by decide +kernel, by decide +kernel, by decide +kernel⟩, rfl⟩

theorem conclude
    (validCuts : ∀ p ∈ lanes, SubRefuteOneOf roles p.1 (p.2-1))
    (checked : roots.all refuted = true) : SubRefuteOneOf roles cell budget :=
  prove_submat_one_symmetric FirstOmitOne_valid validCuts legalSymmetries checked

end PEqualNP.Lease125030FastLower.FirstOmitOne
