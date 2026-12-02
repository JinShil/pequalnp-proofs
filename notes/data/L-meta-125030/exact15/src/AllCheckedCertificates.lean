import RefinedMoves

namespace PEqualNP.Lease125030FastLower

def AllChecked {α : Type} (check : α → Bool) : List α → Prop
  | [] => True
  | x :: xs => check x = true ∧ AllChecked check xs

theorem AllChecked.to_all {α : Type} (check : α → Bool) (xs : List α)
    (verified : AllChecked check xs) : xs.all check = true := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    change check x = true ∧ AllChecked check rest at verified
    simp only [List.all_cons, verified.1, ih verified.2, Bool.and_self]

theorem fromCheckedGroups {α β : Type} (decode : α → β) (check : β → Bool)
    (groups : List (List α)) {result : List β}
    (enumerated : groups.flatten.map decode = result)
    (verified : AllChecked (fun group => group.all (fun ticket => check (decode ticket))) groups) :
    result.all check = true := by
  have checks := AllChecked.to_all _ groups verified
  rw [← enumerated]
  apply List.all_eq_true.mpr
  intro step member
  obtain ⟨code, occurs, rfl⟩ := List.mem_map.mp member
  obtain ⟨group, hg, hc⟩ := List.mem_flatten.mp occurs
  exact List.all_eq_true.mp (List.all_eq_true.mp checks group hg) code hc

theorem fromSpecifiedGroups {α β : Type} (decode : α → β) (check : β → Bool)
    (packedCheck : α → Bool) (same : ∀ ticket, packedCheck ticket = check (decode ticket))
    (groups : List (List α)) {result : List β}
    (enumerated : groups.flatten.map decode = result)
    (verified : AllChecked (fun group => group.all packedCheck) groups) :
    result.all check = true := by
  have checks := AllChecked.to_all (fun group => group.all packedCheck) groups verified
  rw [← enumerated]
  apply List.all_eq_true.mpr
  intro step member
  obtain ⟨code, occurs, rfl⟩ := List.mem_map.mp member
  obtain ⟨group, hg, hc⟩ := List.mem_flatten.mp occurs
  exact (same code).symm.trans (List.all_eq_true.mp (List.all_eq_true.mp checks group hg) code hc)

theorem compiledFromFrame {α : Type} (compiled : Nat → α → Bool) (decode : α → Bool × St)
    (run : Nat → Bool → St → Bool)
    (formula : ∀ (time : Nat) (packet : α),
      compiled time packet = !run time (decode packet).1 (decode packet).2)
    (budget used : Nat) (packet : α) (frame : Bool × St)
    (sameFrame : frame = decode packet) (sameBudget : used = budget)
    (verified : !run used frame.1 frame.2 = true) :
    compiled budget packet = true := by
  rw [formula]
  cases sameFrame
  cases sameBudget
  exact verified

end PEqualNP.Lease125030FastLower
