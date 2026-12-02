import LowerFourteenCompose
import PlainOneAssembleKnown

namespace PEqualNP.Lease125030FastLower
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem checkedFourteen :
    ∀ C : Circuit, FanInTwo C → NestedCover.ReadsBack 12 C →
      PEqualNP.NotBracket.notCount C ≤ 1 →
      PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 19491975612 (6*i.val+j.val)) C →
      14 ≤ C.size :=
  fourteenExclusionFrom PlainOne.completePacked

end PEqualNP.Lease125030FastLower

