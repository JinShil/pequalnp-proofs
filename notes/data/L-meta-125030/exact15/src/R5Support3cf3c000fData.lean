import OneSymmetricProof

namespace PEqualNP.Lease125030FastLower.R5Support3cf3c000f
open PEqualNP.Lease125030FastLower
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def R5Support3cf3c000f_inputs : List W := [⟨0xf, 0x3ffff, 0xc06030180c0603, 0x3f9fc, 0xc06030180ff9fc, 0x0, 0x0, 0x0⟩, ⟨0x3c0000, 0xffffc0000, 0x30180c06030180c, 0xf9fcc0000, 0x30180cf9fcc180c, 0x1, 0x0, 0x1⟩, ⟨0xf000000, 0x3ffff000000000, 0xc06030180c06030, 0x39fcf000000000, 0xc39fcf180c06030, 0x0, 0x0, 0x0⟩, ⟨0x41040001, 0x1ff007fc0000, 0x1048241209048241, 0x1be006f80000, 0x10483be20ef88241, 0x0, 0x0, 0x0⟩, ⟨0x82080002, 0x7fc0000ff8000000, 0x482412090482412, 0x7b40000f68000000, 0x7b42412f68482412, 0x0, 0x0, 0x0⟩, ⟨0x104100004, 0x1ff, 0x29148a45229148a4, 0x15b, 0x29148a452291495b, 0x0, 0x0, 0x0⟩, ⟨0x208200008, 0x3fe0000003fe00, 0x4221108844221108, 0x1ee0000001ee00, 0x421ef0884421ef08, 0x0, 0x0, 0x0⟩]
def R5Support3cf3c000f_lanes : List (Nat × Nat) := [(0x3cf00000f, 9)]
abbrev R5Support3cf3c000f_roots : List St :=
  (R5Support3cf3c000f_inputs.sublists.filter (okRoot 0x7fffffffffffffff 0x20 0x20 9)).map
    (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
abbrev R5Support3cf3c000f_goal : St → Bool := fun s => !isGoalW 0x890c000c s.ws
abbrev R5Support3cf3c000f_kids (k : Nat) : St → List St := kidsL 0x3cf3c000f 0x7fffffffffffffff 0x20 k
abbrev R5Support3cf3c000f_check (k : Nat) (s : St) : Bool :=
  !noptF 0x3cf3c000f 0x890c000c 0x346300003 0x7fffffffffffffff 0x20 k s.ls s.pz s.ws

lemma R5Support3cf3c000f_valid :
    checkNodeOf rawNoR5 0x3cf3c000f 0x890c000c 0x346300003 0x7fffffffffffffff 0x20 0x20
      9 R5Support3cf3c000f_lanes R5Support3cf3c000f_inputs = true := by decide +kernel

def permutations : List CellSwaps := []
abbrev roles := rawNoR5
abbrev cell : Nat := 0x3cf3c000f
abbrev target : Nat := 0x890c000c
abbrev neg : Nat := 0x346300003
abbrev pairBits : Nat := 0x7fffffffffffffff
abbrev guard : Nat := 0x20
abbrev budget : Nat := 9
abbrev inputRoles := listedInputs roles cell
abbrev lanes := R5Support3cf3c000f_lanes
abbrev roots := R5Support3cf3c000f_roots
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
  expandSymmetricOne permutations inputRoles lanes 0x3cf3c000f 0x890c000c 0x346300003 0x7fffffffffffffff 0x20 6 roots labelCheck allChecked
theorem legalSymmetries :
    ∀ sw ∈ permutations, ∃ sym : MaskSymmetry cell target (avMOf roles cell), sym.swaps = sw := by
  intro sw hp
  simp only [permutations, List.mem_cons, List.not_mem_nil, or_false] at hp

theorem conclude
    (validCuts : ∀ p ∈ lanes, SubRefuteOneOf roles p.1 (p.2-1))
    (checked : roots.all refuted = true) : SubRefuteOneOf roles cell budget :=
  prove_submat_one_symmetric R5Support3cf3c000f_valid validCuts legalSymmetries checked

end PEqualNP.Lease125030FastLower.R5Support3cf3c000f
