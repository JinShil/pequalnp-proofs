import OneSymmetricProof

namespace PEqualNP.Lease125030FastLower.R5Support7df7c001f
open PEqualNP.Lease125030FastLower
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def R5Support7df7c001f_inputs : List W := [⟨0x1f, 0x3fffffff, (Nat.lor (Nat.shiftLeft 0xc0300c0 64) 0x300c0300c0300c03), 0x3fcff3fc, (Nat.lor (Nat.shiftLeft 0xc0300c0 64) 0x300c0300ffcff3fc), 0x0, 0x0, 0x0⟩, ⟨0x7c0000, 0xfffffffc0000000, (Nat.lor (Nat.shiftLeft 0x300c0300 64) 0xc0300c0300c0300c), 0xfcff3fcc0000000, (Nat.lor (Nat.shiftLeft 0x300c0300 64) 0xcfcff3fcc0c0300c), 0x41000, 0x0, 0x41000⟩, ⟨0x1f000000, (Nat.lor (Nat.shiftLeft 0xffff 64) 0xf000000000000000), (Nat.lor (Nat.shiftLeft 0x1c0701c07 64) 0x1c0701c0701c070), (Nat.lor (Nat.shiftLeft 0xe3f8 64) 0xf000000000000000), (Nat.lor (Nat.shiftLeft 0x1c070e3f8 64) 0xf1c0701c0701c070), 0x0, 0x0, 0x0⟩, ⟨0x41040001, (Nat.lor (Nat.shiftLeft 0x3f 64) 0xf00000ffc0000000), (Nat.lor (Nat.shiftLeft 0x204812048 64) 0x1204812048120481), (Nat.lor (Nat.shiftLeft 0x37 64) 0xe00000df80000000), (Nat.lor (Nat.shiftLeft 0x204812077 64) 0xe20481df88120481), 0x0, 0x0, 0x0⟩, ⟨0x82080002, (Nat.lor (Nat.shiftLeft 0x3ff0000 64) 0x3ff0000000000), (Nat.lor (Nat.shiftLeft 0x48120481 64) 0x2048120481204812), (Nat.lor (Nat.shiftLeft 0x3ed0000 64) 0x3ed0000000000), (Nat.lor (Nat.shiftLeft 0x4bed0481 64) 0x204bed0481204812), 0x0, 0x0, 0x0⟩, ⟨0x104100004, 0x3ff, (Nat.lor (Nat.shiftLeft 0x491244912 64) 0x4491244912449124), 0x2db, (Nat.lor (Nat.shiftLeft 0x491244912 64) 0x44912449124492db), 0x1, 0x0, 0x1⟩, ⟨0x208200008, (Nat.lor (Nat.shiftLeft 0xffc0 64) 0xffc00), (Nat.lor (Nat.shiftLeft 0x822088220 64) 0x8822088220882208), (Nat.lor (Nat.shiftLeft 0x7dc0 64) 0x7dc00), (Nat.lor (Nat.shiftLeft 0x822087de0 64) 0x882208822087de08), 0x0, 0x0, 0x0⟩, ⟨0x410400010, (Nat.lor (Nat.shiftLeft 0xffc000000 64) 0xffc00003ff00000), (Nat.lor (Nat.shiftLeft 0x100401004 64) 0x100401004010040), (Nat.lor (Nat.shiftLeft 0xefc000000 64) 0xefc00003bf00000), (Nat.lor (Nat.shiftLeft 0xefc401004 64) 0xefc40103bf10040), 0x40040, 0x0, 0x40040⟩]
def R5Support7df7c001f_lanes : List (Nat × Nat) := [(0x6db6c001b, 10), (0x3cf3c000f, 10), (0x7df00001f, 10), (0x3cf00000f, 9)]
abbrev R5Support7df7c001f_roots : List St :=
  (R5Support7df7c001f_inputs.sublists.filter (okRoot (Nat.lor (Nat.shiftLeft 0xfffffffff 64) 0xffffffffffffffff) 0x820820 0x860820 10)).map
    (fun l => ⟨0, Nat.sub 0x860820 (sumC l), l⟩)
abbrev R5Support7df7c001f_goal : St → Bool := fun s => !isGoalW 0x4894c001c s.ws
abbrev R5Support7df7c001f_kids (k : Nat) : St → List St := kidsL 0x7df7c001f (Nat.lor (Nat.shiftLeft 0xfffffffff 64) 0xffffffffffffffff) 0x820820 k
abbrev R5Support7df7c001f_check (k : Nat) (s : St) : Bool :=
  !noptF 0x7df7c001f 0x4894c001c 0x356300003 (Nat.lor (Nat.shiftLeft 0xfffffffff 64) 0xffffffffffffffff) 0x820820 k s.ls s.pz s.ws

lemma R5Support7df7c001f_valid :
    checkNodeOf rawNoR5 0x7df7c001f 0x4894c001c 0x356300003 (Nat.lor (Nat.shiftLeft 0xfffffffff 64) 0xffffffffffffffff) 0x820820 0x860820
      10 R5Support7df7c001f_lanes R5Support7df7c001f_inputs = true := by decide +kernel

def permutations : List CellSwaps := []
abbrev roles := rawNoR5
abbrev cell : Nat := 0x7df7c001f
abbrev target : Nat := 0x4894c001c
abbrev neg : Nat := 0x356300003
abbrev pairBits : Nat := (Nat.lor (Nat.shiftLeft 0xfffffffff 64) 0xffffffffffffffff)
abbrev guard : Nat := 0x820820
abbrev budget : Nat := 10
abbrev inputRoles := listedInputs roles cell
abbrev lanes := R5Support7df7c001f_lanes
abbrev roots := R5Support7df7c001f_roots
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
  expandSymmetricOne permutations inputRoles lanes 0x7df7c001f 0x4894c001c 0x356300003 (Nat.lor (Nat.shiftLeft 0xfffffffff 64) 0xffffffffffffffff) 0x820820 7 roots labelCheck allChecked
theorem legalSymmetries :
    ∀ sw ∈ permutations, ∃ sym : MaskSymmetry cell target (avMOf roles cell), sym.swaps = sw := by
  intro sw hp
  simp only [permutations, List.mem_cons, List.not_mem_nil, or_false] at hp

theorem conclude
    (validCuts : ∀ p ∈ lanes, SubRefuteOneOf roles p.1 (p.2-1))
    (checked : roots.all refuted = true) : SubRefuteOneOf roles cell budget :=
  prove_submat_one_symmetric R5Support7df7c001f_valid validCuts legalSymmetries checked

end PEqualNP.Lease125030FastLower.R5Support7df7c001f
