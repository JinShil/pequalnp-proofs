import RootSymmetry
import OneProjection

namespace PEqualNP.Lease125030FastLower

theorem permGateWord_trace_one (swaps : List (Nat × Nat)) {m target inverter : Nat}
    {zs : List Nat} {s : Finset Nat} (trace : liveTrace (bopM m) (onlyInversion m inverter) target zs s) :
    liveTrace (bopM (permGateWord swaps m)) (onlyInversion (permGateWord swaps m) (permGateWord swaps inverter))
      (permGateWord swaps target) (zs.map (permGateWord swaps)) (s.image (permGateWord swaps)) := by
  induction zs generalizing s with
  | nil =>
    change s = {target} at trace
    simp [trace, liveTrace]
  | cons z zs ih =>
    rcases trace with ⟨_, ⟨a, rest, edge, fresh, all, rfl⟩, after⟩
    let f := permGateWord swaps
    change ∃ s', liveStep (bopM (f m)) (onlyInversion (f m) (f inverter)) (s.image f) (f z) s' ∧
      liveTrace (bopM (f m)) (onlyInversion (f m) (f inverter)) (f target) (zs.map f) s'
    refine ⟨(insert z rest).image f, ⟨a.image f, rest.image f, ?_, ?_, ?_, ?_⟩, ih after⟩
    · rcases edge with ⟨x, y, distinct, rfl, hb⟩ | ⟨x, rfl, hu⟩
      · exact Or.inl ⟨f x, f y, fun eq => distinct (permGateWord_inj swaps eq),
          by simp, permGateWord_bop swaps hb⟩
      · have h := Finset.mem_filter.mp hu
        exact Or.inr ⟨f x, by simp, Finset.mem_filter.mpr
          ⟨permGateWord_uop swaps h.1, congrArg f h.2⟩⟩
    · rintro hm
      obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm
      have same : v = z := permGateWord_inj swaps eq
      exact fresh (same ▸ hv)
    · rw [all, Finset.image_union]
    · rw [Finset.image_insert]

theorem min_symmetric_trace_one {m target k : Nat} {av : Finset Nat}
    (possible : ∃ inverter, build (bopM m) (onlyInversion m inverter) target k av) :
    ∃ (inverter : Nat) (zs : List Nat) (s : Finset Nat), zs.length ≤ k ∧ s ⊆ av ∧
      livePor (bopM m) (onlyInversion m inverter) target 0 zs s ∧ zs.Nodup ∧
      (∀ z ∈ zs, z ∉ av) ∧
      (∀ f : MaskSymmetry m target av, bankWeight s ≤ bankWeight (s.image (permGateWord f.swaps))) ∧
      match zs with
      | [] => True
      | z :: _ => ∀ f : MaskSymmetry m target av, s.image (permGateWord f.swaps) = s →
          z ≤ permGateWord f.swaps z := by
  classical
  let hk : ∃ n, ∃ inverter, build (bopM m) (onlyInversion m inverter) target n av := ⟨k, possible⟩
  let minK := Nat.find hk
  obtain ⟨code, optimal⟩ := Nat.find_spec hk
  have minK_le : minK ≤ k := Nat.find_min' hk possible
  let hW : ∃ w, ∃ s ⊆ av, (∃ d, build (bopM m) (onlyInversion m d) target minK s) ∧
      bankWeight s = w := ⟨bankWeight av, av, Finset.Subset.refl _, ⟨code, optimal⟩, rfl⟩
  obtain ⟨bank, hBank, ⟨seed, canBuild⟩, weight⟩ := Nat.find_spec hW
  have shortest (inv : Nat) : ∀ zs, zs.length < minK → ∀ s ⊆ av,
      ¬ liveTrace (bopM m) (onlyInversion m inv) target zs s := by
    intro zs shorter s ss ht
    exact Nat.find_min hk shorter ⟨inv, build_subset (liveTrace_to_build ht) ss⟩
  have existing : ∃ zs, zs.length = minK ∧ ∃ inv, ∃ s ⊆ bank,
      liveTrace (bopM m) (onlyInversion m inv) target zs s := by
    obtain ⟨zs, hb, s, hs, ht⟩ := compress_trace canBuild
    exact ⟨zs, le_antisymm hb (Nat.le_of_not_gt (fun h => shortest seed zs h _ (hs.trans hBank) ht)), seed, s, hs, ht⟩
  obtain ⟨zs, hSize, ⟨inverter, s, hs, trace⟩, lex⟩ := exists_lex_min minK
    (fun xs => ∃ inv, ∃ s ⊆ bank, liveTrace (bopM m) (onlyInversion m inv) target xs s) existing
  have hav : s ⊆ av := hs.trans hBank
  have hpor := suffix_por_of_min hs (fun xs h ss hi => shortest inverter xs h ss (hi.trans hBank))
    (fun ys h fit => lex ys h ⟨inverter, fit⟩) zs [] s rfl hSize rfl trace
  have noCollision : ¬ ((∃ z ∈ zs, z ∈ av) ∨ ¬ zs.Nodup) := by
    intro collision
    have less : countFresh zs av < minK := hSize ▸ countFresh_lt collision
    exact Nat.find_min hk less ⟨inverter, liveTrace_replay trace hav⟩
  refine ⟨inverter, zs, s, by simpa only [hSize] using minK_le, hav,
    by simpa using hpor, by by_contra hn; exact noCollision (Or.inr hn), ?_, ?_, ?_⟩
  · intro z hz raw
    exact noCollision (Or.inl ⟨z,hz,raw⟩)
  · intro f
    have imageTrace := permGateWord_trace_one f.swaps trace
    rw [f.cell_fixed, f.goal_fixed] at imageTrace
    have projected := liveTrace_to_build imageTrace
    rw [List.length_map, hSize] at projected
    have imageSub : s.image (permGateWord f.swaps) ⊆ av := by
      intro x hx
      have hx' := (Finset.image_subset_image hav) hx
      rwa [f.avail_fixed] at hx'
    have best := Nat.find_min' hW ⟨s.image (permGateWord f.swaps), imageSub,
      ⟨permGateWord f.swaps inverter, projected⟩, rfl⟩
    apply (bankWeight_mono hs).trans
    rw [weight]
    exact best
  · cases zs with
    | nil => trivial
    | cons z tail =>
      intro f same
      apply Nat.le_of_not_gt
      intro below
      have hImage := permGateWord_trace_one f.swaps trace
      rw [f.cell_fixed, f.goal_fixed, same] at hImage
      exact lex _ (by simpa using hSize) ⟨permGateWord f.swaps inverter, s, hs, hImage⟩ (Or.inl below)


end PEqualNP.Lease125030FastLower
