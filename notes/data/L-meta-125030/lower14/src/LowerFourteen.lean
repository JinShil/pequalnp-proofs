import BoundTransfers
import SecondOmitElevenData
import RefinedRoot

namespace PEqualNP.Lease125030FastLower

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem lift_mask_refutation {raw : List Nat} {small big k : Nat}
    (nested : small &&& big = small)
    (positive : TARGET_FULL &&& small ≠ 0) (negative : TARGET_FULL &&& small ≠ small)
    (proved : SubRefuteOneOf raw small k) : SubRefuteOneOf raw big k := by
  intro inverter buildable
  obtain ⟨labels,cap,s,inputs,trace⟩ := compress_trace buildable
  have commute (x : Nat) : (x &&& big) &&& small = x &&& small := by
    rw [Nat.and_assoc, Nat.and_comm big small, nested]
  have allowed : ∀ w ∈ s, inAvailM small (avMOf raw small) (w &&& small) := by
    intro w hw
    have input := inputs hw
    simp only [avMOf, Finset.mem_filter, List.mem_toFinset, List.mem_map] at input
    obtain ⟨⟨z,hz,rfl⟩,_,_⟩ := input
    rw [commute]
    by_cases zero : z &&& small = 0
    · exact Or.inl zero
    · by_cases one : z &&& small = small
      · exact Or.inr (Or.inl one)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,hz,rfl⟩),zero,one⟩))
  obtain ⟨budget, cost, projected⟩ := liveTrace_proj_submat_one nested
    (by rwa [commute]) (by rwa [commute]) labels s (avMOf raw small) trace allowed
  rw [commute] at projected
  exact proved (inverter &&& small) (build_mono projected (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem omitFive_through_eleven
    (q1 : SubRefuteOneOf rawNoR5 0xefbec003b 10) (q2 : SubRefuteOneOf rawNoR5 0xbefbc002f 10) :
    SubRefuteOneOf rawNoR5 withoutMiddleRows 11 := by
  change SubRefuteOneOf rawNoR5 SecondOmitEleven.cell SecondOmitEleven.budget
  exact prove_submat_refined SecondOmitEleven.SecondOmitEleven_valid
    (by
      intro pair member
      simp only [SecondOmitEleven.SecondOmitEleven_lanes, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact q1
      · exact q2)
    SecondOmitEleven.legalSymmetries (by decide +kernel)


theorem circuit_refuted_at {k : Nat} (never : SubRefuteOneOf INP_ALL CELL_FULL k)
    (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ k)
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

theorem finish_at_thirteen
    (four : SubRefuteOneOf INP_ALL fourByFiveA 11)
    (five : SubRefuteOneOf rawNoR2 fiveByFiveA 11)
    (last : SubRefuteOneOf rawNoR5 withoutMiddleRows 11) :
    SubRefuteOneOf INP_ALL CELL_FULL 13 := by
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
      · have mirrored : SubRefuteOneOf rawNoR2 fiveByFiveB 11 :=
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

theorem fourteen_for_every_circuit
    (main : SubRefuteOneOf INP_ALL fourByFiveA 11)
    (q1 : SubRefuteOneOf rawNoR5 0xefbec003b 10) (q2 : SubRefuteOneOf rawNoR5 0xbefbc002f 10)
    (C : Circuit) (hf : FanInTwo C) (one : PEqualNP.NotBracket.notCount C ≤ 1)
    (hrep : PEqualNP.Represents.Represents
      (fun (i j : Fin 6) => Nat.testBit 19491975612 (6*i.val+j.val)) C) : 14 ≤ C.size := by
  have noTwo : SubRefuteOneOf rawNoR2 fiveByFiveA 11 :=
    lift_mask_refutation (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (remove_row_two_bound main)
  have excludes := finish_at_thirteen main noTwo (omitFive_through_eleven q1 q2)
  by_contra h
  exact circuit_refuted_at excludes C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) one hrep

end PEqualNP.Lease125030FastLower
