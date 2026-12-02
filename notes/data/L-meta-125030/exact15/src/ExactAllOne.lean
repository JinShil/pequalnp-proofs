import ExactReductionOne
import RootSymmetryOne

namespace PEqualNP.Lease125030FastLower
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem transport_restricted_bound {raw : List Nat} {a b k : Nat} (swaps : List (Nat × Nat))
    (maskEq : permGateWord swaps b = a)
    (goalEq : permGateWord swaps (TARGET_FULL &&& b) = TARGET_FULL &&& a)
    (inputsEq : (avMOf raw b).image (permGateWord swaps) = avMOf raw a)
    (source : SubRefuteOneOf raw a k) : SubRefuteOneOf raw b k := by
  intro inverter candidate
  obtain ⟨zs, budget, s, included, trace⟩ := compress_trace candidate
  have projected := permGateWord_trace_one swaps trace
  rw [maskEq, goalEq] at projected
  have fits : s.image (permGateWord swaps) ⊆ avMOf raw a := by
    rw [← inputsEq]
    exact Finset.image_subset_image included
  have shorter := build_mono (build_subset (liveTrace_to_build projected) fits) (by simpa using budget)
  exact source _ shorter

theorem finish_from_three_restricted_bounds
    (four : SubRefuteOneOf INP_ALL fourByFiveA 11)
    (five : SubRefuteOneOf rawNoR2 fiveByFiveA 12)
    (last : SubRefuteOneOf rawNoR5 withoutMiddleRows 12) :
    SubRefuteOneOf INP_ALL CELL_FULL 14 := by
  intro inverter possible
  have hGoal : TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
  rw [hGoal] at possible
  obtain ⟨zs, size, s, inputs, chosenTrace⟩ := compress_trace possible
  have trace := broaden_trace chosenTrace
  have row2or5 : 258048 ∈ s ∨ 67645734912 ∈ s :=
    forced_selector inputs trace (p := 12) (q := 30)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases row5 : 67645734912 ∈ s
  · have column45 : 17452565520 ∈ s ∨ 34905131040 ∈ s :=
      forced_selector inputs trace (p := 34) (q := 35)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    by_cases row2 : 258048 ∈ s
    · rcases column45 with col4 | col5
      · have mirrored : SubRefuteOneOf INP_ALL fourByFiveB 11 :=
          transport_restricted_bound swapLastColumns (by decide +kernel) (by decide +kernel) (by decide +kernel) four
        have three := savings_triple (mask := fourByFiveB)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) row2 row5 col4
          (by decide +kernel) (by decide +kernel) (by decide +kernel)
        exact no_one_trace_with_savings mirrored (by decide +kernel) (by decide +kernel)
          (by decide +kernel) chosenTrace inputs (by omega)
      · have three := savings_triple (mask := fourByFiveA)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) row2 row5 col5
          (by decide +kernel) (by decide +kernel) (by decide +kernel)
        exact no_one_trace_with_savings four (by decide +kernel) (by decide +kernel)
          (by decide +kernel) chosenTrace inputs (by omega)
    · have narrowed : s ⊆ avMOf rawNoR2 CELL_FULL := subset_omit inputs row2
      rcases column45 with col4 | col5
      · have mirrored : SubRefuteOneOf rawNoR2 fiveByFiveB 12 :=
          transport_restricted_bound swapLastColumns (by decide +kernel) (by decide +kernel) (by decide +kernel) five
        have two := savings_pair (mask := fiveByFiveB) (by decide +kernel) row5 col4
          (by decide +kernel) (by decide +kernel)
        exact no_one_trace_with_savings mirrored (by decide +kernel) (by decide +kernel)
          (by decide +kernel) chosenTrace narrowed (by omega)
      · have two := savings_pair (mask := fiveByFiveA) (by decide +kernel) row5 col5
          (by decide +kernel) (by decide +kernel)
        exact no_one_trace_with_savings five (by decide +kernel) (by decide +kernel)
          (by decide +kernel) chosenTrace narrowed (by omega)
  · have narrowed : s ⊆ avMOf rawNoR5 CELL_FULL := subset_omit inputs row5
    have row2 := row2or5.resolve_right row5
    have row1or5 : 4032 ∈ s ∨ 67645734912 ∈ s :=
      forced_selector inputs trace (p := 8) (q := 32)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have row1 := row1or5.resolve_right row5
    have two := savings_pair (mask := withoutMiddleRows) (by decide +kernel) row1 row2
      (by decide +kernel) (by decide +kernel)
    exact no_one_trace_with_savings last (by decide +kernel) (by decide +kernel)
      (by decide +kernel) chosenTrace narrowed (by omega)

theorem lower_from_restricted_cases
    (four : SubRefuteOneOf INP_ALL fourByFiveA 11)
    (five : SubRefuteOneOf rawNoR2 fiveByFiveA 12)
    (last : SubRefuteOneOf rawNoR5 withoutMiddleRows 12)
    (C : Circuit) (basis : FanInTwo C) (one : PEqualNP.NotBracket.notCount C ≤ 1)
    (rep : PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 19491975612 (6*i.val+j.val)) C) :
    15 ≤ C.size := by
  by_contra below
  exact circuit_refuted (finish_from_three_restricted_bounds four five last) C
    (fun g hg => ⟨(basis g hg).1, (basis g hg).2⟩) (by omega) one rep


end PEqualNP.Lease125030FastLower
