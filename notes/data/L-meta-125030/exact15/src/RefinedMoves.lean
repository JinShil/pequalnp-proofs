import RefinedSearch

namespace PEqualNP.Lease125030FastLower

def refinedMoves (raw : List Nat) (projections : List (Nat × List Nat)) (lanes : List (Nat × Nat))
    (h w cell pairs guard budget : Nat) (parent : Bool × St) : List (Bool × St) :=
  if refinedEntry h w pairs parent.1 parent.2 then
    let legal := refinedChild raw projections lanes guard parent.2
    ((binaryKids cell pairs guard budget parent.2).filterMap legal |>.map (parent.1, ·)) ++
      (if parent.1 then [] else ((unaryKids cell pairs guard budget parent.2).filterMap legal |>.map (true,·)))
  else []

theorem expandRefinedMoves (raw : List Nat) (projections : List (Nat × List Nat)) (lanes : List (Nat × Nat))
    (h w cell target ngoal pairs guard k : Nat) (parent : Bool × St)
    (ng : isGoalW target parent.2.ws = false)
    (tiles : (refinedMoves raw projections lanes h w cell pairs guard (k+2) parent).all
      (fun c => !runRefined raw projections lanes h w cell target ngoal pairs guard (k+2) c.1 c.2) = true) :
    !runRefined raw projections lanes h w cell target ngoal pairs guard (k+3) parent.1 parent.2 = true := by
  let after := runRefined raw projections lanes h w cell target ngoal pairs guard (k+2)
  change !(refinedStep raw projections lanes h w cell target pairs guard (k+2) after parent.1 parent.2) = true
  rw [refinedStep_eq]
  have noMove :
      ((refinedMoves raw projections lanes h w cell pairs guard (k+2) parent).any
        (fun c => after c.1 c.2)) = false := by
    apply Bool.eq_false_iff.mpr
    intro found
    obtain ⟨c, member, hr⟩ := List.any_eq_true.mp found
    have contra := List.all_eq_true.mp tiles _ member
    change !(after c.1 c.2) = true at contra
    simp only [hr] at contra
    exact Bool.false_ne_true contra
  cases ha : refinedEntry h w pairs parent.1 parent.2
  · simp
  · simp only [refinedMoves, ha, ↓reduceIte, List.any_append, List.any_map] at noMove
    cases hb : parent.1 <;>
      simpa [ha, hb, ng, orB_eq, Function.comp_def] using noMove

end PEqualNP.Lease125030FastLower

