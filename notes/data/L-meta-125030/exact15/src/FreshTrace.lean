import LowerSearchBase

namespace PEqualNP.Lease125030FastLower

section Fresh

variable {α : Type} [DecidableEq α]

def countFresh : List α → Finset α → Nat
  | [], _ => 0
  | z :: zs, seen => (if z ∈ seen then 0 else 1) + countFresh zs (insert z seen)

theorem countFresh_le (zs : List α) (seen : Finset α) : countFresh zs seen ≤ zs.length := by
  induction zs generalizing seen with
  | nil => rfl
  | cons z zs ih =>
    have h := ih (insert z seen)
    by_cases hz : z ∈ seen <;> simp only [countFresh, hz, ↓reduceIte, List.length_cons] <;> omega

theorem countFresh_lt {zs : List α} {seen : Finset α}
    (collision : (∃ z ∈ zs, z ∈ seen) ∨ ¬ zs.Nodup) :
    countFresh zs seen < zs.length := by
  induction zs generalizing seen with
  | nil => simp at collision
  | cons z zs ih =>
    by_cases h : z ∈ seen
    · have hl := countFresh_le zs (insert z seen)
      simp only [countFresh, h, ↓reduceIte, List.length_cons]
      omega
    · have tailCollision : (∃ w ∈ zs, w ∈ insert z seen) ∨ ¬ zs.Nodup := by
        rcases collision with ⟨w, hw, hm⟩ | dup
        · rcases List.mem_cons.mp hw with rfl | ht
          · exact (h hm).elim
          · exact Or.inl ⟨w, ht, Finset.mem_insert_of_mem hm⟩
        · by_cases hz : z ∈ zs
          · exact Or.inl ⟨z, hz, Finset.mem_insert_self _ _⟩
          · exact Or.inr (fun hnd => dup (List.nodup_cons.mpr ⟨hz, hnd⟩))
      have hl := ih tailCollision
      simp only [countFresh, h, ↓reduceIte, List.length_cons]
      omega

theorem liveTrace_replay {bop : α → α → Finset α} {uop : α → Finset α} {goal : α}
    {zs : List α} {s seen : Finset α} (trace : liveTrace bop uop goal zs s) (included : s ⊆ seen) :
    build bop uop goal (countFresh zs seen) seen := by
  induction zs generalizing s seen with
  | nil =>
    change s = {goal} at trace
    exact included (trace ▸ Finset.mem_singleton_self _)
  | cons z zs ih =>
    rcases trace with ⟨_, ⟨op, rest, edge, _, hStart, rfl⟩, tailTrace⟩
    have hRest : rest ⊆ seen := Finset.Subset.trans (hStart ▸ Finset.subset_union_right) included
    have tail := ih tailTrace (Finset.insert_subset_insert z hRest)
    by_cases hz : z ∈ seen
    · simpa [countFresh, hz, Finset.insert_eq_of_mem hz] using tail
    · have nextCount : countFresh (z :: zs) seen = countFresh zs (insert z seen) + 1 := by
        simp [countFresh, hz, Nat.add_comm]
      rw [nextCount]
      rcases edge with ⟨a, b, hab, rfl, hx⟩ | ⟨a, rfl, hx⟩
      · exact Or.inr (Or.inl ⟨a, included (hStart ▸ Finset.mem_union_left _ (by simp)),
          b, included (hStart ▸ Finset.mem_union_left _ (by simp)), hab, z, hx, tail⟩)
      · exact Or.inr (Or.inr ⟨a, included (hStart ▸ Finset.mem_union_left _ (by simp)), z, hx, tail⟩)

end Fresh

theorem exists_min_por_fresh {bop : Nat → Nat → Finset Nat} {uop : Nat → Finset Nat}
    {goal budget : Nat} {seen : Finset Nat}
    (possible : build bop uop goal budget seen) :
    ∃ zs : List Nat, zs.length ≤ budget ∧ zs.Nodup ∧ (∀ z ∈ zs, z ∉ seen) ∧
      ∃ s ⊆ seen, livePor bop uop goal 0 zs s := by
  classical
  let h : ∃ k, build bop uop goal k seen := ⟨budget, possible⟩
  let min := Nat.find h
  obtain ⟨zs, hlen, s, hs, hpor⟩ := exists_min_por (Nat.find_spec h)
  have hmin : min ≤ budget := Nat.find_min' h possible
  have hnot : ¬ ((∃ z ∈ zs, z ∈ seen) ∨ ¬ zs.Nodup) := by
    intro bad
    have better := countFresh_lt bad
    have replay := liveTrace_replay (livePor_to_trace hpor) hs
    exact Nat.find_min h (better.trans_le hlen) replay
  refine ⟨zs, hlen.trans hmin, by by_contra hd; exact hnot (Or.inr hd), ?_, s, hs, hpor⟩
  intro z hz seenZ
  exact hnot (Or.inl ⟨z, hz, seenZ⟩)

end PEqualNP.Lease125030FastLower
