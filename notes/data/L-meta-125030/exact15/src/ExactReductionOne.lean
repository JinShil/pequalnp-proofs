import OneProjection
import FinishSmallRestrictions

namespace PEqualNP.Lease125030FastLower
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem finish_from_three_one_bounds
    (four : SubRefuteOf INP_ALL fourByFiveA 11)
    (five : SubRefuteOf rawNoR2 fiveByFiveA 12)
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
      · have mirrored : SubRefuteOf INP_ALL fourByFiveB 11 :=
          swap_bank_bound (by decide +kernel) (by decide +kernel) (by decide +kernel) four
        have three := savings_triple (mask := fourByFiveB)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) row2 row5 col4
          (by decide +kernel) (by decide +kernel) (by decide +kernel)
        exact no_trace_with_savings mirrored (by decide +kernel) (by decide +kernel)
          (by decide +kernel) trace inputs (by omega)
      · have three := savings_triple (mask := fourByFiveA)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) row2 row5 col5
          (by decide +kernel) (by decide +kernel) (by decide +kernel)
        exact no_trace_with_savings four (by decide +kernel) (by decide +kernel)
          (by decide +kernel) trace inputs (by omega)
    · have narrowed : s ⊆ avMOf rawNoR2 CELL_FULL := subset_omit inputs row2
      rcases column45 with col4 | col5
      · have mirrored : SubRefuteOf rawNoR2 fiveByFiveB 12 :=
          swap_bank_bound (by decide +kernel) (by decide +kernel) (by decide +kernel) five
        have two := savings_pair (mask := fiveByFiveB) (by decide +kernel) row5 col4
          (by decide +kernel) (by decide +kernel)
        exact no_trace_with_savings mirrored (by decide +kernel) (by decide +kernel)
          (by decide +kernel) trace narrowed (by omega)
      · have two := savings_pair (mask := fiveByFiveA) (by decide +kernel) row5 col5
          (by decide +kernel) (by decide +kernel)
        exact no_trace_with_savings five (by decide +kernel) (by decide +kernel)
          (by decide +kernel) trace narrowed (by omega)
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

theorem circuit_refuted (never : SubRefuteOneOf INP_ALL CELL_FULL 14)
    (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 14)
    (notSmall : PEqualNP.NotBracket.notCount C ≤ 1)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (19491975612 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  let values := inversionValues C.gates X_FULL 12
  have small : values.card ≤ 1 :=
    (inversionValues_card_le C.gates X_FULL 12).trans notSmall
  obtain ⟨inverter, bounds⟩ : ∃ z, ∀ n ∈ values, n = z := by
    by_cases someWord : values.Nonempty
    · obtain ⟨z, hz⟩ := someWord
      exact ⟨z, fun n hn => Finset.card_le_one.mp small n hn z hz⟩
    · exact ⟨0, fun n hn => (someWord ⟨n,hn⟩).elim⟩
  have issued := to_buildSelected C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 values
    12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv (Finset.Subset.refl _) C.output hfin
  have hb := build_mono (restrict_unary_outputs bounds issued) hs
  rw [← hTARGET_proper.2.2] at hb
  exact never inverter hb

theorem lower_from_three_cases
    (four : SubRefuteOf INP_ALL fourByFiveA 11)
    (five : SubRefuteOf rawNoR2 fiveByFiveA 12)
    (last : SubRefuteOneOf rawNoR5 withoutMiddleRows 12)
    (C : Circuit) (basis : FanInTwo C) (one : PEqualNP.NotBracket.notCount C ≤ 1)
    (rep : PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 19491975612 (6*i.val+j.val)) C) :
    15 ≤ C.size := by
  by_contra below
  exact circuit_refuted (finish_from_three_one_bounds four five last) C
    (fun g hg => ⟨(basis g hg).1, (basis g hg).2⟩) (by omega) one rep

end PEqualNP.Lease125030FastLower
