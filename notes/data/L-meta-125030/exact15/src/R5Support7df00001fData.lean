import OneSymmetricProof

namespace PEqualNP.Lease125030FastLower.R5Support7df00001f
open PEqualNP.Lease125030FastLower
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def R5Support7df00001f_inputs : List W := [⟨0x1f, 0xffffff, 0x3030303030303, 0xfcfcfc, 0x3030303fcfcfc, 0x0, 0x0, 0x0⟩, ⟨0x1f000000, 0xffff000000, 0x1c1c1c1c1c1c1c, 0xe3e3000000, 0x1c1ce3e31c1c1c, 0x0, 0x0, 0x0⟩, ⟨0x41000001, 0xff000000, 0x21212121212121, 0xde000000, 0x212121de212121, 0x0, 0x0, 0x0⟩, ⟨0x82000002, 0xff0000000000, 0x6060606060606, 0xf90000000000, 0x6f90606060606, 0x0, 0x0, 0x0⟩, ⟨0x104000004, 0xff, 0x48484848484848, 0xb7, 0x484848484848b7, 0x0, 0x0, 0x0⟩, ⟨0x208000008, 0xff0000ff00, 0x80808080808080, 0x7f00007f00, 0x80807f80807f80, 0x0, 0x0, 0x0⟩, ⟨0x410000010, 0xff000000ff0000, 0x10101010101010, 0xef000000ef0000, 0xef101010ef1010, 0x1, 0x0, 0x1⟩]
def R5Support7df00001f_lanes : List (Nat × Nat) := [(0x3cf00000f, 9)]
abbrev R5Support7df00001f_roots : List St :=
  (R5Support7df00001f_inputs.sublists.filter (okRoot 0xffffffffffffff 0x20 0x20 9)).map
    (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
abbrev R5Support7df00001f_goal : St → Bool := fun s => !isGoalW 0x48900001c s.ws
abbrev R5Support7df00001f_kids (k : Nat) : St → List St := kidsL 0x7df00001f 0xffffffffffffff 0x20 k
abbrev R5Support7df00001f_check (k : Nat) (s : St) : Bool :=
  !noptF 0x7df00001f 0x48900001c 0x356000003 0xffffffffffffff 0x20 k s.ls s.pz s.ws

lemma R5Support7df00001f_valid :
    checkNodeOf rawNoR5 0x7df00001f 0x48900001c 0x356000003 0xffffffffffffff 0x20 0x20
      9 R5Support7df00001f_lanes R5Support7df00001f_inputs = true := by decide +kernel

def permutations : List CellSwaps := []
abbrev roles := rawNoR5
abbrev cell : Nat := 0x7df00001f
abbrev target : Nat := 0x48900001c
abbrev neg : Nat := 0x356000003
abbrev pairBits : Nat := 0xffffffffffffff
abbrev guard : Nat := 0x20
abbrev budget : Nat := 9
abbrev inputRoles := listedInputs roles cell
abbrev lanes := R5Support7df00001f_lanes
abbrev roots := R5Support7df00001f_roots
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
  expandSymmetricOne permutations inputRoles lanes 0x7df00001f 0x48900001c 0x356000003 0xffffffffffffff 0x20 6 roots labelCheck allChecked
theorem legalSymmetries :
    ∀ sw ∈ permutations, ∃ sym : MaskSymmetry cell target (avMOf roles cell), sym.swaps = sw := by
  intro sw hp
  simp only [permutations, List.mem_cons, List.not_mem_nil, or_false] at hp

theorem conclude
    (validCuts : ∀ p ∈ lanes, SubRefuteOneOf roles p.1 (p.2-1))
    (checked : roots.all refuted = true) : SubRefuteOneOf roles cell budget :=
  prove_submat_one_symmetric R5Support7df00001f_valid validCuts legalSymmetries checked

end PEqualNP.Lease125030FastLower.R5Support7df00001f
