import PairRectangle
import CollapseInvariant
import OneFast

namespace PEqualNP.Lease125030FastLower

def refinedEntry (height width pairs : Nat) (seen : Bool) (s : St) : Bool :=
  if seen then Nat.beq (ncuts false s.ws) pairs else inversionRectangle height width pairs s.ws

def refinedChild (input : List Nat) (projections : List (Nat × List Nat)) (lanes : List (Nat × Nat))
    (guard : Nat) (parent child : St) : Option St :=
  (tightenedChild input lanes guard child).bind fun c =>
    let fresh := rebateHead projections parent c
    if Nat.beq (Nat.land fresh.pz guard) guard then some fresh else none

def refinedStep (raw : List Nat) (projections : List (Nat × List Nat)) (lanes : List (Nat × Nat))
    (height width cell target pairs guard budget : Nat) (next : Bool → St → Bool) (seen : Bool) (s : St) : Bool :=
  if refinedEntry height width pairs seen s then
    let callback (mode : Bool) (rank balance : Nat) (wires : List W) :=
      (refinedChild raw projections lanes guard s ⟨rank,balance,wires⟩).elim false (next mode)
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

theorem refinedStep_eq (raw : List Nat) (projections : List (Nat × List Nat)) (lanes : List (Nat × Nat))
    (height width cell target pairs guard budget : Nat) (next : Bool → St → Bool) (seen : Bool) (s : St) :
    refinedStep raw projections lanes height width cell target pairs guard budget next seen s =
    (if refinedEntry height width pairs seen s then
      let legal := refinedChild raw projections lanes guard s
      orB (isGoalW target s.ws) (orB
        ((binaryKids cell pairs guard budget s).filterMap legal |>.any (next seen))
        (if seen then false else (unaryKids cell pairs guard budget s).filterMap legal |>.any (next true)))
    else false) := by
  unfold refinedStep binaryKids unaryKids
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

def runRefined (raw : List Nat) (projections : List (Nat × List Nat)) (lanes : List (Nat × Nat))
    (height width cell target ngoal pairs guard : Nat) : Nat → Bool → St → Bool :=
  Nat.rec (motive := fun _ => Bool → St → Bool)
    (fun _ s => isGoalW target s.ws) (fun k previous =>
    Nat.rec (motive := fun _ => Bool → St → Bool)
      (fun _ s => reach1W target ngoal s.ws) (fun r _ =>
      Nat.rec (motive := fun _ => Bool → St → Bool)
        (fun _ s => reach2W cell target ngoal s.ws) (fun _ _ =>
          refinedStep raw projections lanes height width cell target pairs guard k previous) r) k)

def fastRefined (raw : List Nat) (lanes : List (Nat × Nat))
    (cell target ngoal pairs guard : Nat) : Nat → Bool → St → Bool :=
  runRefined (listedInputs raw cell) (projectedBank raw lanes) lanes
    (pairRows cell target).length (pairColumns cell target).length cell target ngoal pairs guard

end PEqualNP.Lease125030FastLower
