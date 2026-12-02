import PEqualNP.Defs
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Lease125030Fifteen

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

-- A circuit on the five nonconstant rows, with one OR gate for the remaining row.
def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 6]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [13, 8]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [12, 5]⟩,
    ⟨.or, [9, 17]⟩,
    ⟨.and, [15, 18]⟩,
    ⟨.or, [3, 19]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [16, 21]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.and, [20, 23]⟩,
    ⟨.or, [24, 22]⟩,
    ⟨.or, [2, 25]⟩], 26⟩

set_option maxRecDepth 100000 in
theorem upper : ∃ C : Circuit,
    FanInTwo C ∧
    NestedCover.ReadsBack 12 C ∧
    PEqualNP.NotBracket.notCount C ≤ 1 ∧
    C.size ≤ 15 ∧
    PEqualNP.Represents.Represents
      (fun (i j : Fin 6) => Nat.testBit 19491975612 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · unfold NestedCover.ReadsBack NestedCover.gateAt
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel

end PEqualNP.Lease125030Fifteen
