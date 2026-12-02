import BankLowerBase

namespace PEqualNP.Lease125030FastLower

def swapGateWord (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))

theorem swapGateWord_bit (i j w k : Nat) :
    (swapGateWord i j w).testBit k = w.testBit (Equiv.swap i j k) := by
  by_cases eqij : i = j
  · subst j
    simp [swapGateWord]
  by_cases ki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h.symm
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold swapGateWord
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]

def permGateWord : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => swapGateWord i j (permGateWord xs w)

def permGateIndex : List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (permGateIndex xs)

theorem permGateWord_bit (xs : List (Nat × Nat)) (w k : Nat) :
    (permGateWord xs w).testBit k = w.testBit (permGateIndex xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)

theorem permGateWord_inj (xs : List (Nat × Nat)) : Function.Injective (permGateWord xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩ := (permGateIndex xs).surjective k
  simpa only [permGateWord_bit] using congrArg (fun z : Nat => z.testBit j) eq

theorem permGateWord_and (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a &&& b) = permGateWord xs a &&& permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_land]

theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ||| b) = permGateWord xs a ||| permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_lor]

theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ^^^ b) = permGateWord xs a ^^^ permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_xor]

theorem permGateWord_zero (xs : List (Nat × Nat)) : permGateWord xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [permGateWord_bit]

theorem permGateWord_build (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
    build (bopM m) (uopM m) g k s →
    build (bopM (permGateWord xs m)) (uopM (permGateWord xs m))
      (permGateWord xs g) k (s.image (permGateWord xs)) := by
  let f := permGateWord xs
  have fi : Function.Injective f := permGateWord_inj xs
  have z0 : f 0 = 0 := permGateWord_zero xs
  have proper {x : Nat} (hn : x ≠ 0 ∧ x ≠ m) : f x ≠ 0 ∧ f x ≠ f m :=
    ⟨fun eq => hn.1 (fi (eq.trans z0.symm)),fun eq => hn.2 (fi eq)⟩
  induction k generalizing s with
  | zero =>
    intro h
    exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨a,ha,z,hz,next⟩)
    · exact Or.inl (ih s skip)
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun e => ne (fi e), f z, Finset.mem_filter.mpr ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
      · simpa only [Finset.image_insert] using ih _ next
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
        ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
      · simpa only [Finset.image_insert] using ih _ next


def rawWithout (word : Nat) : List Nat := INP_ALL.filter (· != word)

def rawNoR2 : List Nat := rawWithout 258048
def rawNoR5 : List Nat := rawWithout 67645734912
def fourByFiveA : Nat := 0x1f7c07df
def fourByFiveB : Nat := 0x2fbc0bef
def fiveByFiveA : Nat := 0x1f7df7df
def fiveByFiveB : Nat := 0x2fbefbef
def withoutMiddleRows : Nat := 0xffffc003f

def swapLastColumns : List (Nat × Nat) :=
  [(4,5), (10,11), (16,17), (22,23), (28,29), (34,35)]

theorem swap_bank_bound {raw : List Nat} {a b k : Nat}
    (maskEq : permGateWord swapLastColumns b = a)
    (goalEq : permGateWord swapLastColumns (TARGET_FULL &&& b) = (TARGET_FULL &&& a))
    (inputsEq : (avMOf raw b).image (permGateWord swapLastColumns) = avMOf raw a)
    (left : SubRefuteOf raw a k) : SubRefuteOf raw b k := by
  intro right
  have shifted := permGateWord_build swapLastColumns b
    (TARGET_FULL &&& b) k (avMOf raw b) right
  rw [maskEq, goalEq, inputsEq] at shifted
  exact left shifted

theorem live_separating_input {p q : Nat} (same : CELL_FULL.testBit p = CELL_FULL.testBit q)
    (opposed : TARGET_FULL.testBit p ≠ TARGET_FULL.testBit q) {zs : List Nat} {s : Finset Nat}
    (trace : liveTrace (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL zs s) :
    ∃ w ∈ s, w.testBit p ≠ w.testBit q := by
  apply liveTrace_separates (fun w => w.testBit p ≠ w.testBit q) opposed _ _ trace
  · intro a b z hz diff
    by_contra sameAB
    push Not at sameAB
    simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz.1 with rfl | rfl
    · exact diff (by simp [Nat.testBit_land, sameAB.1, sameAB.2])
    · exact diff (by simp [Nat.testBit_lor, sameAB.1, sameAB.2])
  · intro a z hz diff ha
    have hz' := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
    exact diff (by simp [hz', Nat.testBit_xor, same, ha])

theorem allRaw_full {w : Nat} (source : w ∈ avMOf INP_ALL CELL_FULL) : w ∈ INP_ALL := by
  have h : INP_ALL.map (· &&& CELL_FULL) = INP_ALL := by decide +kernel
  have mem := (Finset.mem_filter.mp source).1
  simpa only [List.mem_toFinset, h] using mem

theorem subset_omit {word : Nat} {s : Finset Nat} (included : s ⊆ avMOf INP_ALL CELL_FULL)
    (absent : word ∉ s) : s ⊆ avMOf (rawWithout word) CELL_FULL := by
  have rawSubset : ∀ w ∈ INP_ALL, w &&& CELL_FULL = w := by decide +kernel
  intro w hw
  obtain ⟨⟨raw, rawIn, eq⟩, notZero, notConstant⟩ := by
    simpa only [avMOf, Finset.mem_filter, List.mem_toFinset, List.mem_map] using included hw
  rw [rawSubset _ rawIn] at eq
  subst raw
  have rawNe : w ≠ word := fun h => absent (h ▸ hw)
  apply Finset.mem_filter.mpr
  refine ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, ?_, rawSubset _ rawIn⟩), notZero, notConstant⟩
  simp [rawWithout, rawIn, rawNe]

theorem forced_selector {s : Finset Nat} {zs : List Nat} {p q a b : Nat}
    (inputs : s ⊆ avMOf INP_ALL CELL_FULL)
    (trace : liveTrace (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL zs s)
    (equalCells : CELL_FULL.testBit p = CELL_FULL.testBit q)
    (opposed : TARGET_FULL.testBit p ≠ TARGET_FULL.testBit q)
    (only : ∀ w ∈ INP_ALL, w.testBit p ≠ w.testBit q → w = a ∨ w = b) :
    a ∈ s ∨ b ∈ s := by
  obtain ⟨sep, member, diff⟩ := live_separating_input equalCells opposed trace
  rcases only _ (allRaw_full (inputs member)) diff with rfl | rfl
  · exact Or.inl member
  · exact Or.inr member

theorem savings_pair {s : Finset Nat} {mask a b : Nat} (distinct : a ≠ b)
    (ha : a ∈ s) (hb : b ∈ s) (fa : isFlatOn mask a = true) (fb : isFlatOn mask b = true) :
    2 ≤ (s.filter (fun w => isFlatOn mask w = true)).card := by
  have included : ({a,b} : Finset Nat) ⊆ s.filter (fun w => isFlatOn mask w = true) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨ha, fa⟩
    · exact Finset.mem_filter.mpr ⟨hb, fb⟩
  simpa [Finset.card_pair distinct] using Finset.card_le_card included

theorem savings_triple {s : Finset Nat} {mask a b c : Nat} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (fa : isFlatOn mask a = true) (fb : isFlatOn mask b = true) (fc : isFlatOn mask c = true) :
    3 ≤ (s.filter (fun w => isFlatOn mask w = true)).card := by
  have included : ({a,b,c} : Finset Nat) ⊆ s.filter (fun w => isFlatOn mask w = true) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨ha, fa⟩
    · exact Finset.mem_filter.mpr ⟨hb, fb⟩
    · exact Finset.mem_filter.mpr ⟨hc, fc⟩
  simpa [ab, ac, Finset.card_pair bc] using Finset.card_le_card included

theorem finish_from_three_bounds
    (four : SubRefuteOf INP_ALL fourByFiveA 11)
    (five : SubRefuteOf rawNoR2 fiveByFiveA 12)
    (last : SubRefuteOf rawNoR5 withoutMiddleRows 12) :
    SubRefuteOf INP_ALL CELL_FULL 14 := by
  intro possible
  have hGoal : TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
  rw [hGoal] at possible
  obtain ⟨zs, size, s, inputs, trace⟩ := compress_trace possible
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
    exact no_trace_with_savings last (by decide +kernel) (by decide +kernel)
      (by decide +kernel) trace narrowed (by omega)

end PEqualNP.Lease125030FastLower
