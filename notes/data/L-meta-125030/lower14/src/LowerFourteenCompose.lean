import LowerFourteen
import CertifiedComposition
import Core135805d7PackedReplay
import Core175805d6PackedReplay
import Cored3403cfPackedReplay
import Cycle10PackedReplay
import Diagonal10HardRootReplay
import R5Support7df00001fPackedReplay
import R5Support6db6c001bPackedReplay
import R5Supporte79e40039PackedReplay
import R5Supportebae8003aPackedReplay

namespace PEqualNP.Lease125030FastLower

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem fourteenExclusionFrom (ordinary : ReplaysPlainOne) :
    ∀ C : Circuit, FanInTwo C → NestedCover.ReadsBack 12 C →
      PEqualNP.NotBracket.notCount C ≤ 1 →
      PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 19491975612 (6*i.val+j.val)) C →
      14 ≤ C.size := by
  intro C hf reads one valid
  have baseA := bound135805d7 Core135805d7.checkedRoots
  have baseB := bound175805d6 Core175805d6.checkedRoots
  have baseCycle := boundd3403cf Cored3403cf.checkedRoots
  have cycle := boundf3c03cf Cycle10.checkedRoots baseCycle (boundb3c03cb baseCycle)
  have diagonal := bound175c05d7 Diagonal10.checkedRoots baseA baseB
  have first := bound1f7c07df ordinary (bound1e78079e diagonal) (bound1d74075d diagonal)
    (bound1b6c06db diagonal) diagonal cycle
  have smallR5 := bound3cf00000fNoRowFive certifiedCore3cf00000f
  have smallMirror := boundaeb00002bNoRowFive smallR5
  have largeR5 := bound3cf3c000fNoRowFive certifiedR5Support3cf3c000f smallR5
  have normalR5 := bound7df00001fNoRowFive R5Support7df00001f.checkedRoots smallR5
  have altR5 := boundefb00003bNoRowFive normalR5
  have diagonalR5 := remove_row_five_bound (boundaebac002b diagonal)
  have smallAR5 := remove_row_five_bound (boundaeba40029 baseB)
  have smallBR5 := remove_row_five_bound (bound8eba4002b baseA)
  have supp1 := boundebae8003aNoRowFive R5Supportebae8003a.checkedRoots
  have supp2 := bounde79e40039NoRowFive R5Supporte79e40039.checkedRoots
  have supp3 := bound6db6c001bNoRowFive R5Support6db6c001b.checkedRoots
  have omittedColumn1 := boundefbec003bNoRowFive certifiedR5Supportefbec003b
    supp1 supp2 diagonalR5 supp3 altR5 smallMirror smallAR5 smallBR5
  have omittedColumn2 := boundbefbc002fNoRowFive certifiedR5Supportbefbc002f
    diagonalR5 largeR5 smallMirror smallR5 smallAR5 smallBR5
  exact fourteen_for_every_circuit first omittedColumn1 omittedColumn2 C hf one valid

end PEqualNP.Lease125030FastLower

