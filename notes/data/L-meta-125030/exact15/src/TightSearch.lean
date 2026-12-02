import BankLowerBase

namespace PEqualNP.Lease125030FastLower

def exactWire (lanes : List (Nat × Nat)) (wire : W) : W :=
  let a := packFlatA wire.tt lanes
  let b := packFlatB wire.tt lanes
  { wire with a := a, b := b, c := Nat.lor a b }

def tightenHead (lanes : List (Nat × Nat)) (state : St) : St :=
  match state.ws with
  | [] => state
  | w :: tail =>
    let update := exactWire lanes w
    ⟨state.ls, Nat.sub state.pz (Nat.sub update.c w.c), update :: tail⟩

def reachTight (raw : List Nat) (lanes : List (Nat × Nat)) (cell target ngoal pairs guard : Nat) :
    Nat → St → Bool :=
  Nat.rec (motive := fun _ => St → Bool)
    (fun s => isGoalW target s.ws) (fun k previous =>
    Nat.rec (motive := fun _ => St → Bool)
      (fun s => reach1W target ngoal s.ws) (fun r _ =>
      Nat.rec (motive := fun _ => St → Bool)
        (fun s => reach2W cell target ngoal s.ws) (fun _ _ s =>
          stepF cell target pairs guard k (fun ls pz ws =>
            if raw.contains ls then false else
            let b := tightenHead lanes ⟨ls, pz, ws⟩
            if Nat.beq (Nat.land b.pz guard) guard then previous b else false)
            s.ls s.pz s.ws) r) k)

end PEqualNP.Lease125030FastLower
