import LowerSearchBase
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Lease125030FastLower

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

attribute [local instance] lineDegreeGateOpDecEq

theorem gate_stepM_tagged {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, inAvailM CELL_FULL av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM CELL_FULL av z ∨ (g.op ≠ GateOp.not ∧ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
        (g.op = GateOp.not ∧ ∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → CELL_FULL.testBit r = false := fun r hr => by rw [testBit_CELL]; simp; omega
  have hmk' : ∀ r, r < NM → CELL_FULL.testBit r = true := fun r hr => by rw [testBit_CELL]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_CELL (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_CELL (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨by simp, _, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_CELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_CELL (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨by simp, _, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def allowedInversions (cell : Nat) (values : Finset Nat) (a : Nat) : Finset Nat :=
  (uopM cell a).filter (· ∈ values)

def inversionValues : List Gate → List (List Bool) → Nat → Finset Nat
  | [], _, _ => ∅
  | g :: gs, W, rows =>
      let next := W.map (fun w => step w g)
      let tail := inversionValues gs next (rows + 1)
      if g.op = GateOp.not then insert (beh next rows) tail else tail

theorem inversionValues_card_le (gs : List Gate) (W : List (List Bool)) (rows : Nat) :
    (inversionValues gs W rows).card ≤ (gs.filter (fun g => decide (g.op = GateOp.not))).length := by
  induction gs generalizing W rows with
  | nil => simp [inversionValues]
  | cons g gs ih =>
    by_cases hg : g.op = GateOp.not
    · simp only [inversionValues, hg, ↓reduceIte, decide_true, List.filter_cons, List.length_cons]
      exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (ih _ _))
    · simpa [inversionValues, hg] using ih (W.map (fun w => step w g)) (rows + 1)

theorem to_buildSelected (gs : List Gate) (valid : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) (values : Finset Nat) :
    ∀ (L : Nat) (W : List (List Bool)) (av : Finset Nat),
      (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → inversionValues gs W L ⊆ values →
      ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      build (bopM CELL_FULL) (allowedInversions CELL_FULL values) TARGET_FULL gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ inv _ o out
    rcases (out ▸ inv o) with zero | one | free
    · exact absurd zero ht0
    · exact absurd one ht1
    · exact free
  | cons g gs ih =>
    intro L W av hLen hCells inv covers o out
    obtain ⟨z, operation, hz⟩ := gate_stepM_tagged hLen hCells av inv g (valid g (by simp))
    let next := W.map (fun w => step w g)
    have newLength : ∀ w ∈ next, w.length = L + 1 := by
      intro w hw
      obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
      simp [step, hLen w0 hw0]
    have sameCells : next.length = NM := by simp [next, hCells]
    have tailValid : ∀ g ∈ gs, okGateN g := fun g hg => valid g (List.mem_cons_of_mem _ hg)
    have tailCovers : inversionValues gs next (L + 1) ⊆ values := by
      intro word member
      apply covers
      by_cases hg : g.op = GateOp.not
      · simpa [inversionValues, hg, next] using
          (Finset.mem_insert_of_mem member : word ∈ insert (beh next L) (inversionValues gs next (L + 1)))
      · simpa [inversionValues, hg, next] using member
    have extend (b : Finset Nat) (has : inAvailM CELL_FULL b z) (larger : av ⊆ b) :
        ∀ i, inAvailM CELL_FULL b (beh next i) := by
      intro i
      by_cases hi : i = L
      · subst i
        rw [show beh next L = z from hz]
        exact has
      · rw [show beh next i = beh W i from beh_old hLen g hi]
        rcases inv i with h0 | h1 | member
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (larger member))
    have added : ∀ i, inAvailM CELL_FULL (insert z av) (beh next i) :=
      extend _ (Or.inr (Or.inr (Finset.mem_insert_self _ _))) (Finset.subset_insert _ _)
    rw [List.length_cons]
    rcases operation with available | ⟨_, a, ha, b, hb, hab, computed⟩ | ⟨gNot, a, ha, computed⟩
    · exact Or.inl (ih tailValid (L + 1) next av newLength sameCells
        (extend av available (Finset.Subset.refl _)) tailCovers o out)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, computed,
        ih tailValid (L + 1) next (insert z av) newLength sameCells added tailCovers o out⟩)
    · have marked : z ∈ values := covers (by simp [inversionValues, gNot, hz])
      exact Or.inr (Or.inr ⟨a, ha, z, Finset.mem_filter.mpr ⟨computed, marked⟩,
        ih tailValid (L + 1) next (insert z av) newLength sameCells added tailCovers o out⟩)

end PEqualNP.Lease125030FastLower
