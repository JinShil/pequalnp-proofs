import OneSymmetricProof

namespace PEqualNP.Lease125030FastLower

deriving instance DecidableEq for W, St

abbrev GatePacket := Bool × Nat × Nat × Nat

def collectTail (input : List W) (roots : List W) : Nat :=
  let raw := input.map W.tt
  roots.foldr (fun w upper => (raw.idxOf w.tt) + 1 + 16 * upper) 0

def collectPacket (input : List W) (s : Bool × St) : GatePacket :=
  (s.1, s.2.ls, s.2.pz, collectTail input s.2.ws.tail)

def decodeTail (input : List W) : Nat → Nat → List W :=
  Nat.rec (motive := fun _ => Nat → List W) (fun _ => [])
    (fun _ rest word =>
      let slot := word &&& 15
      if slot = 0 then []
      else input.getD (slot-1) ⟨0,0,0,0,0,0,0,0⟩ :: rest (word >>> 4))

def decodePacket (input : List W) (cell goal : Nat) (cuts : List (Nat × Nat)) (p : GatePacket) : Bool × St :=
  let rank := p.2.1
  let word := mkW (mkPairs cell goal (List.range NM)) cuts rank
  (p.1, ⟨rank,p.2.2.1,word :: decodeTail input 16 p.2.2.2⟩)

end PEqualNP.Lease125030FastLower
