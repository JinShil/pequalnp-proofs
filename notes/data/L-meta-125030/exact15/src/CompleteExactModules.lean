import CertifiedComposition
import Core135805d7PackedReplay
import Core175805d6PackedReplay
import Cored3403cfPackedReplay
import Cycle10PackedReplay
import Diagonal10HardRootReplay
import Diagonal11PackedRecovered
import PlainOneAssembleKnown
import FirstOmitOneAssembleKnown
import R5Support7df00001fPackedReplay
import R5Support6db6c001bPackedReplay
import R5Supporte79e40039PackedReplay
import R5Supportebae8003aPackedReplay
import R5Supportdf7dc0037PackedRecovered
import SecondOmitOneAssembleKnown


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

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Lease125030FastLower

theorem PEqualNP.Outside.V_meta_125030__k15 :
    (∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 12 C ∧
      PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 15 ∧
      PEqualNP.Represents.Represents
        (fun (i j : Fin 6) => Nat.testBit 19491975612 (6 * i.val + j.val)) C) ∧
    (∀ C : Circuit, FanInTwo C → NestedCover.ReadsBack 12 C →
      PEqualNP.NotBracket.notCount C ≤ 1 →
      PEqualNP.Represents.Represents
        (fun (i j : Fin 6) => Nat.testBit 19491975612 (6 * i.val + j.val)) C → 15 ≤ C.size) := by
  refine ⟨PEqualNP.Lease125030Fifteen.upper, ?_⟩
  exact checkedLower Core135805d7.checkedRoots Core175805d6.checkedRoots Cored3403cf.checkedRoots
    Cycle10.checkedRoots Diagonal10.checkedRoots Diagonal11.checkedRoots PlainOne.completePacked
    FirstOmitOne.completePacked R5Support7df00001f.checkedRoots R5Support6db6c001b.checkedRoots
    R5Supporte79e40039.checkedRoots R5Supportebae8003a.checkedRoots R5Supportdf7dc0037.checkedRoots
    SecondOmitOne.completePacked
