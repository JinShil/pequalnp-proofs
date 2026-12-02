import FinishSmallRestrictions
import FreshTrace

namespace PEqualNP.Lease125030FastLower

structure MaskSymmetry (cell target : Nat) (avail : Finset Nat) where
  swaps : List (Nat × Nat)
  cell_fixed : permGateWord swaps cell = cell
  goal_fixed : permGateWord swaps target = target
  avail_fixed : avail.image (permGateWord swaps) = avail

theorem permGateWord_bop (swaps : List (Nat × Nat)) {m a b z : Nat}
    (hz : z ∈ bopM m a b) :
    permGateWord swaps z ∈ bopM (permGateWord swaps m)
      (permGateWord swaps a) (permGateWord swaps b) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
  refine ⟨?_, ?_, ?_⟩
  · rcases hz.1 with rfl | rfl
    · exact Or.inl (permGateWord_and swaps a b)
    · exact Or.inr (permGateWord_or swaps a b)
  · intro he
    apply hz.2.1 (permGateWord_inj swaps (he.trans (permGateWord_zero swaps).symm))
  · intro he
    exact hz.2.2 (permGateWord_inj swaps he)

theorem permGateWord_uop (swaps : List (Nat × Nat)) {m a z : Nat}
    (hz : z ∈ uopM m a) :
    permGateWord swaps z ∈ uopM (permGateWord swaps m) (permGateWord swaps a) := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz ⊢
  exact ⟨by rw [hz.1, permGateWord_xor], fun he =>
    hz.2.1 (permGateWord_inj swaps (he.trans (permGateWord_zero swaps).symm)),
    fun he => hz.2.2 (permGateWord_inj swaps he)⟩

theorem permGateWord_trace (swaps : List (Nat × Nat)) {m target : Nat}
    {zs : List Nat} {s : Finset Nat} (trace : liveTrace (bopM m) (uopM m) target zs s) :
    liveTrace (bopM (permGateWord swaps m)) (uopM (permGateWord swaps m))
      (permGateWord swaps target) (zs.map (permGateWord swaps)) (s.image (permGateWord swaps)) := by
  induction zs generalizing s with
  | nil =>
    change s = {target} at trace
    simp [trace, liveTrace]
  | cons z zs ih =>
    rcases trace with ⟨_, ⟨a, rest, edge, fresh, all, rfl⟩, after⟩
    let f := permGateWord swaps
    change ∃ s', liveStep (bopM (f m)) (uopM (f m)) (s.image f) (f z) s' ∧
      liveTrace (bopM (f m)) (uopM (f m)) (f target) (zs.map f) s'
    refine ⟨(insert z rest).image f, ⟨a.image f, rest.image f, ?_, ?_, ?_, ?_⟩, ih after⟩
    · rcases edge with ⟨x, y, distinct, rfl, hb⟩ | ⟨x, rfl, hu⟩
      · exact Or.inl ⟨f x, f y, fun eq => distinct (permGateWord_inj swaps eq),
          by simp, permGateWord_bop swaps hb⟩
      · exact Or.inr ⟨f x, by simp, permGateWord_uop swaps hu⟩
    · rintro hm
      obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm
      have same : v = z := permGateWord_inj swaps eq
      exact fresh (same ▸ hv)
    · rw [all, Finset.image_union]
    · rw [Finset.image_insert]

def bankWeight (s : Finset Nat) : Nat := s.sum id

theorem bankWeight_mono {s t : Finset Nat} (h : s ⊆ t) :
    bankWeight s ≤ bankWeight t := by
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

theorem min_symmetric_trace {m target k : Nat} {av : Finset Nat}
    (possible : build (bopM m) (uopM m) target k av) :
    ∃ (zs : List Nat) (s : Finset Nat), zs.length ≤ k ∧ s ⊆ av ∧
      livePor (bopM m) (uopM m) target 0 zs s ∧
      (∀ z ∈ zs, z ∉ av) ∧
      (∀ f : MaskSymmetry m target av, bankWeight s ≤ bankWeight (s.image (permGateWord f.swaps))) ∧
      match zs with
      | [] => True
      | z :: _ => ∀ f : MaskSymmetry m target av, s.image (permGateWord f.swaps) = s →
          z ≤ permGateWord f.swaps z := by
  classical
  let hK : ∃ n, build (bopM m) (uopM m) target n av := ⟨k, possible⟩
  let minK := Nat.find hK
  have optimal := Nat.find_spec hK
  have minK_le : minK ≤ k := Nat.find_min' hK possible
  let hW : ∃ w, ∃ s ⊆ av, build (bopM m) (uopM m) target minK s ∧ bankWeight s = w :=
    ⟨bankWeight av, av, Finset.Subset.refl _, optimal, rfl⟩
  obtain ⟨bank, hBank, canBuild, weight⟩ := Nat.find_spec hW
  have shortest : ∀ zs, zs.length < minK → ∀ s ⊆ av, ¬ liveTrace (bopM m) (uopM m) target zs s := by
    intro zs shorter s ss ht
    exact Nat.find_min hK shorter (build_subset (liveTrace_to_build ht) ss)
  have existing : ∃ zs, zs.length = minK ∧ ∃ s ⊆ bank, liveTrace (bopM m) (uopM m) target zs s := by
    obtain ⟨zs, hb, s, hs, ht⟩ := compress_trace canBuild
    exact ⟨zs, le_antisymm hb (Nat.le_of_not_gt (fun h => shortest zs h _ (hs.trans hBank) ht)), s, hs, ht⟩
  obtain ⟨zs, hSize, ⟨s, hs, trace⟩, lex⟩ := exists_lex_min minK
    (fun xs => ∃ s ⊆ bank, liveTrace (bopM m) (uopM m) target xs s) existing
  have hav : s ⊆ av := hs.trans hBank
  have hpor := suffix_por_of_min hs (fun xs h ss hi => shortest xs h ss (hi.trans hBank))
    lex zs [] s rfl hSize rfl trace
  refine ⟨zs, s, by simpa only [hSize] using minK_le, hav, by simpa using hpor, ?_, ?_, ?_⟩
  · intro z hz raw
    have less : countFresh zs av < minK := hSize ▸ countFresh_lt (Or.inl ⟨z,hz,raw⟩)
    exact Nat.find_min hK less (liveTrace_replay trace hav)
  · intro f
    have b := permGateWord_build f.swaps m target zs.length s (liveTrace_to_build trace)
    rw [f.cell_fixed, f.goal_fixed, hSize] at b
    have imageSub : s.image (permGateWord f.swaps) ⊆ av := by
      intro x hx
      have hx' := (Finset.image_subset_image hav) hx
      rwa [f.avail_fixed] at hx'
    have best := Nat.find_min' hW ⟨s.image (permGateWord f.swaps), imageSub, b, rfl⟩
    apply (bankWeight_mono hs).trans
    rw [weight]
    exact best
  · cases zs with
    | nil => trivial
    | cons z tail =>
      intro f same
      apply Nat.le_of_not_gt
      intro below
      have hImage := permGateWord_trace f.swaps trace
      rw [f.cell_fixed, f.goal_fixed, same] at hImage
      exact lex _ (by simpa using hSize) ⟨s, hs, hImage⟩ (Or.inl below)

end PEqualNP.Lease125030FastLower
