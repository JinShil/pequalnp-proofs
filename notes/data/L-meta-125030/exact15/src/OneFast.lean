import OneReach

namespace PEqualNP.Lease125030FastLower

def fastOneStep (raw : List Nat) (lanes : List (Nat × Nat))
    (cell target pairs guard budget : Nat) (next : Bool → St → Bool) (seen : Bool) (s : St) : Bool :=
  if !seen || Nat.beq (ncuts false s.ws) pairs then
    let callback (mode : Bool) (rank balance : Nat) (wires : List W) :=
      (tightenedChild raw lanes guard ⟨rank,balance,wires⟩).elim false (next mode)
    let count := lenW s.ws
    let capacity := Nat.succ budget
    orB (isGoalW target s.ws)
      (if Nat.beq count (Nat.succ capacity) then
        if Nat.beq (ncuts false s.ws) pairs then
          bOuter cell pairs guard false capacity count s.ls s.pz (callback seen) s.ws s.ws [] 0
        else false
      else
        orB (bOuter cell pairs guard true capacity count s.ls s.pz (callback seen) s.ws s.ws [] 0)
          (if seen then false else uAux cell pairs guard true capacity count s.ls s.pz
            (callback true) s.ws s.ws [] 0))
  else false

lemma any_option_eq {α β : Type} (f : α → Option β) (test : β → Bool) (inputs : List α) :
    inputs.any (fun x => (f x).elim false test) =
      (inputs.filterMap f).any test := by
  induction inputs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp [List.any_cons, List.filterMap_cons, h, ih]

theorem fastOneStep_eq (raw : List Nat) (lanes : List (Nat × Nat))
    (cell target pairs guard budget : Nat) (next : Bool → St → Bool) (seen : Bool) (s : St) :
    fastOneStep raw lanes cell target pairs guard budget next seen s =
    (if !seen || Nat.beq (ncuts false s.ws) pairs then
      let legal := tightenedChild raw lanes guard
      orB (isGoalW target s.ws) (orB
        ((binaryKids cell pairs guard budget s).filterMap legal |>.any (next seen))
        (if seen then false else (unaryKids cell pairs guard budget s).filterMap legal |>.any (next true)))
    else false) := by
  unfold fastOneStep binaryKids unaryKids
  split
  · cases cap : Nat.beq (lenW s.ws) (Nat.succ (Nat.succ budget))
    · simp only [cap, Bool.false_eq_true, ↓reduceIte, bOuter_eq, uAux_eq]
      congr 1
      have shape (c : St) : (⟨c.ls,c.pz,c.ws⟩ : St) = c := by cases c; rfl
      simp only [shape, any_option_eq]
    · simp only [cap, ↓reduceIte, bOuter_eq]
      have shape (c : St) : (⟨c.ls,c.pz,c.ws⟩ : St) = c := by cases c; rfl
      cases h : Nat.beq (ncuts false s.ws) pairs <;> cases seen <;>
        simp [h, orB_eq, shape, any_option_eq]
  · rfl

def fastReachOne (raw : List Nat) (lanes : List (Nat × Nat))
    (cell target ngoal pairs guard : Nat) : Nat → Bool → St → Bool :=
  Nat.rec (motive := fun _ => Bool → St → Bool)
    (fun _ s => isGoalW target s.ws) (fun k previous =>
    Nat.rec (motive := fun _ => Bool → St → Bool)
      (fun _ s => reach1W target ngoal s.ws) (fun r _ =>
      Nat.rec (motive := fun _ => Bool → St → Bool)
        (fun _ s => reach2W cell target ngoal s.ws) (fun _ _ =>
          fastOneStep raw lanes cell target pairs guard k previous) r) k)

theorem fastReachOne_eq (raw : List Nat) (lanes : List (Nat × Nat))
    (cell target ngoal pairs guard k : Nat) (seen : Bool) (s : St) :
    fastReachOne raw lanes cell target ngoal pairs guard k seen s =
      reachOne raw lanes cell target ngoal pairs guard k seen s := by
  induction k generalizing seen s with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ k =>
        have previous : fastReachOne raw lanes cell target ngoal pairs guard (k + 2) =
            reachOne raw lanes cell target ngoal pairs guard (k + 2) := by
          funext seen s; exact ih seen s
        change fastOneStep raw lanes cell target pairs guard (k+2)
          (fastReachOne raw lanes cell target ngoal pairs guard (k+2)) seen s = _
        rw [previous, fastOneStep_eq]
        rfl

end PEqualNP.Lease125030FastLower
