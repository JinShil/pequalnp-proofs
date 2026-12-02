import OneReach

namespace PEqualNP.Lease125030FastLower

def backwardCuts (ws : List W) : Nat :=
  List.rec 0 (fun w _ tail => Nat.lor (Nat.land w.hi w.s1) tail) ws

def pairRows (cell target : Nat) : List Nat :=
  (List.range NM).filter fun p => cell.testBit p && target.testBit p

def pairColumns (cell target : Nat) : List Nat :=
  (List.range NM).filter fun q => cell.testBit q && !target.testBit q

def pairRowBits (width mask row : Nat) (word : Nat) : Nat :=
  Nat.land (Nat.shiftRight word (row * width)) mask

def forcedPairColumns (width mask missing : Nat) (rows : List Nat) : Nat :=
  List.rec 0 (fun row _ tail => Nat.lor (pairRowBits width mask row missing) tail) rows

def inversionRectangle (height width allPairs : Nat) (s : List W) : Bool :=
  stT (Nat.xor allPairs (ncuts false s)) fun missing =>
  if Nat.beq missing 0 then true else
    let rows := List.range height
    stT (2^width - 1) fun rowMask =>
    stT (forcedPairColumns width rowMask missing rows) fun forced =>
    stT (backwardCuts s) fun reverse =>
    rows.all fun i =>
      Nat.beq (pairRowBits width rowMask i missing) 0 ||
      Nat.beq (Nat.land (pairRowBits width rowMask i reverse) forced) forced

lemma firstForcedInversion {m goal z p q : Nat} {history : List Nat} {s : Finset Nat}
    (hg : goal.testBit p = true ∧ goal.testBit q = false)
    (_masked : m.testBit p = true ∧ m.testBit q = true)
    (trace : liveTrace (bopM m) (onlyInversion m z) goal history s)
    (missing : ∀ w ∈ s, ¬ (w.testBit p = true ∧ w.testBit q = false)) :
    z.testBit p = true ∧ z.testBit q = false := by
  by_contra nz
  let D (w : Nat) := w.testBit p = true ∧ w.testBit q = false
  have impossible : ∀ a, ∀ u ∈ onlyInversion m z a, D u → D a := by
    intro a u hu hd
    have same := (Finset.mem_filter.mp hu).2
    exact (nz (same ▸ hd)).elim
  obtain ⟨w, present, forward⟩ := liveTrace_separates D hg (bopM_mon m p q) impossible trace
  exact missing w present forward

lemma reverseOrNoInversion {m goal z p q : Nat} {history : List Nat} {s : Finset Nat}
    (hz : z.testBit p = true ∧ z.testBit q = false)
    (masked : m.testBit p = true ∧ m.testBit q = true)
    (trace : liveTrace (bopM m) (onlyInversion m z) goal history s)
    (missing : ∀ w ∈ s, ¬ (w.testBit q = true ∧ w.testBit p = false)) :
    liveTrace (bopM m) (fun _ => ∅) goal history s := by
  induction history generalizing s with
  | nil => exact trace
  | cons u tail ih =>
    obtain ⟨next, ⟨a, rest, edge, fresh, all, into⟩, tr⟩ := trace
    have noA : ∀ w ∈ a, ¬ (w.testBit q = true ∧ w.testBit p = false) :=
      fun w hw => missing w (all ▸ Finset.mem_union_left _ hw)
    rcases edge with ⟨l, r, distinct, rfl, connects⟩ | ⟨l, rfl, unary⟩
    · refine ⟨next, ⟨{l,r},rest,Or.inl ⟨l,r,distinct,rfl,connects⟩,fresh,all,into⟩, ?_⟩
      apply ih tr
      intro w hw backward
      rcases Finset.mem_insert.mp (into ▸ hw) with rfl | fromRest
      · rcases bopM_mon m q p l r w connects backward with left | right
        · exact noA l (by simp) left
        · exact noA r (by simp) right
      · exact missing w (all ▸ Finset.mem_union_right _ fromRest) backward
    · have bound := Finset.mem_filter.mp unary
      have gate := bound.1
      rw [uopM, Finset.mem_filter, Finset.mem_singleton] at gate
      have bitsP := congrArg (fun w : Nat => w.testBit p) (bound.2.symm.trans gate.1)
      have bitsQ := congrArg (fun w : Nat => w.testBit q) (bound.2.symm.trans gate.1)
      simp only [hz.1, hz.2, Nat.testBit_xor, masked.1, masked.2] at bitsP bitsQ
      have hp : l.testBit p = false := by cases h : l.testBit p <;> simp [h] at bitsP ⊢
      have hq : l.testBit q = true := by cases h : l.testBit q <;> simp [h] at bitsQ ⊢
      exact (noA l (by simp) ⟨hq,hp⟩).elim

lemma rectangular_reverse_required {m goal z p q pp qq : Nat} {history : List Nat} {s : Finset Nat}
    (hg : goal.testBit p = true ∧ goal.testBit qq = false)
    (hh : goal.testBit pp = true ∧ goal.testBit q = false)
    (masked : m.testBit p = true ∧ m.testBit q = true)
    (maskG : m.testBit p = true ∧ m.testBit qq = true)
    (maskH : m.testBit pp = true ∧ m.testBit q = true)
    (trace : liveTrace (bopM m) (onlyInversion m z) goal history s)
    (missingG : ∀ w ∈ s, ¬ (w.testBit p = true ∧ w.testBit qq = false))
    (missingH : ∀ w ∈ s, ¬ (w.testBit pp = true ∧ w.testBit q = false)) :
    ∃ w ∈ s, w.testBit q = true ∧ w.testBit p = false := by
  by_contra! impossible
  have hZp := (firstForcedInversion hg maskG trace missingG).1
  have hZq := (firstForcedInversion hh maskH trace missingH).2
  have binary := reverseOrNoInversion ⟨hZp,hZq⟩ masked trace (fun w h pair => impossible w h pair.1 pair.2)
  obtain ⟨w, hw, forward⟩ :=
    liveTrace_separates (fun x => x.testBit p = true ∧ x.testBit qq = false)
      hg (bopM_mon m p qq) (by intro a v h; simp at h) binary
  exact missingG w hw forward

theorem mkPairs_get_grid (ps qs : List Nat) (i j : Nat) (hi : i < ps.length) (hj : j < qs.length) :
    (ps.flatMap (fun p => qs.map (p,·)))[i * qs.length + j]? = some (ps[i],qs[j]) := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero, List.flatMap_cons]
      rw [List.getElem?_append_left (by simpa using hj), List.getElem?_map, List.getElem?_eq_getElem hj]
      rfl
    | succ i =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem?_append_right (by simp; rw [Nat.succ_mul]; omega), List.length_map]
      have eq : (i+1)*qs.length+j-qs.length = i*qs.length+j := by
        rw [Nat.succ_mul]; omega
      rw [eq]
      exact ih i (by simpa using hi)

lemma pairRowBits_test (i width word j : Nat) :
    (pairRowBits width (2^width-1) i word).testBit j =
      (decide (j < width) && word.testBit (i*width+j)) := by
  simp [pairRowBits, Nat.testBit_shiftRight, Nat.add_comm]

lemma forcedPairColumns_test (rows : List Nat) (width missing j : Nat) :
    (forcedPairColumns width (2^width-1) missing rows).testBit j =
    rows.any (fun i => (decide (j < width) && missing.testBit (i*width+j))) := by
  induction rows with
  | nil => simp [forcedPairColumns]
  | cons i is ih =>
    change ((pairRowBits width (2^width-1) i missing) |||
      (forcedPairColumns width (2^width-1) missing is)).testBit j = _
    rw [Nat.testBit_lor, pairRowBits_test, ih, List.any_cons]

lemma backwardWire_test {M : Nat} {pairs lanes : List (Nat × Nat)} {w : W}
    (valid : WWF M pairs lanes w) {k p q : Nat}
    (entry : pairs[k]? = some (p,q)) :
    (Nat.land w.hi w.s1).testBit k = (w.tt.testBit q && !w.tt.testBit p) := by
  obtain ⟨hk, eq⟩ := List.getElem?_eq_some_iff.mp entry
  change (w.hi &&& w.s1).testBit k = _
  rw [WWF_testBit_sA valid]
  simp only [hk, ↓reduceDIte, eq, Bool.and_comm]

lemma backwardCuts_test {M : Nat} {pairs lanes : List (Nat × Nat)} {ws : List W}
    (valid : ∀ w ∈ ws, WWF M pairs lanes w) {k p q : Nat}
    (entry : pairs[k]? = some (p,q)) :
    (backwardCuts ws).testBit k = ws.any (fun w => w.tt.testBit q && !w.tt.testBit p) := by
  induction ws with
  | nil => simp [backwardCuts]
  | cons w trail ih =>
    change ((Nat.land w.hi w.s1) ||| backwardCuts trail).testBit k = _
    rw [Nat.testBit_lor, backwardWire_test (valid w (by simp)) entry, List.any_cons]
    congr 1
    exact ih (fun x hx => valid x (by simp [hx]))

theorem inversionRectangle_complete {m goal inverter : Nat} {lanes : List (Nat × Nat)}
    {ws : List W} {history : List Nat}
    (valid : ∀ w ∈ ws, WWF m (mkPairs m goal (List.range NM)) lanes w)
    (trace : liveTrace (bopM m) (onlyInversion m inverter) goal history (ws.map W.tt).toFinset) :
    inversionRectangle (pairRows m goal).length (pairColumns m goal).length
      (2^(mkPairs m goal (List.range NM)).length-1) ws = true := by
  let ps := pairRows m goal
  let qs := pairColumns m goal
  let pairs := mkPairs m goal (List.range NM)
  let width := qs.length
  let mask := 2^width - 1
  let missing := (2^pairs.length - 1) ^^^ ncuts false ws
  let rows := List.range ps.length
  let forced := forcedPairColumns width mask missing rows
  let backward := backwardCuts ws
  have layout (i j : Nat) (hi : i < ps.length) (hj : j < qs.length) :
      pairs[i*width+j]? = some (ps[i],qs[j]) := mkPairs_get_grid ps qs i j hi hj
  have pairGood (i j : Nat) (hi : i < ps.length) (hj : j < qs.length) :
      m.testBit ps[i] = true ∧ goal.testBit ps[i] = true ∧
        m.testBit qs[j] = true ∧ goal.testBit qs[j] = false := by
    obtain ⟨h, equality⟩ := List.getElem?_eq_some_iff.mp (layout i j hi hj)
    exact valid_mkPairs _ _ _ _ (equality ▸ List.getElem_mem h)
  have missingPair (i j : Nat) (hi : i < ps.length) (hj : j < qs.length)
      (h : missing.testBit (i*width+j) = true) :
      ∀ w ∈ (ws.map W.tt).toFinset, ¬ (w.testBit ps[i] = true ∧ w.testBit qs[j] = false) := by
    obtain ⟨index, equality⟩ := List.getElem?_eq_some_iff.mp (layout i j hi hj)
    change ((2^pairs.length-1) ^^^ ncuts false ws).testBit (i*width+j) = true at h
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_ncuts] at h
    simp only [index, decide_true, Bool.true_xor, Bool.not_eq_true'] at h
    intro x hx hd
    obtain ⟨w, member, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    have forward : (wsep false w).testBit (i*width+j) = true := by
      change w.s0.testBit (i*width+j) = true
      rw [WWF_testBit_s0 (valid w member)]
      change (if h : i*width+j < pairs.length then
        w.tt.testBit pairs[i*width+j].1 && !w.tt.testBit pairs[i*width+j].2 else false) = true
      simp only [index, ↓reduceDIte, equality, hd.1, hd.2, Bool.not_false, Bool.and_self]
    exact Bool.false_ne_true (h.symm.trans (List.any_eq_true.mpr ⟨w,member,forward⟩))
  unfold inversionRectangle
  simp only [stT_eq]
  change (if Nat.beq missing 0 then true else
    rows.all fun i => Nat.beq (pairRowBits width mask i missing) 0 ||
      Nat.beq (Nat.land (pairRowBits width mask i backward) forced) forced) = true
  split
  · rfl
  apply List.all_eq_true.mpr
  intro i hrow
  have hi : i < ps.length := List.mem_range.mp hrow
  by_cases hz : pairRowBits width mask i missing = 0
  · simp [hz]
  have existsBit : ∃ j, (pairRowBits width mask i missing).testBit j = true := by
    by_contra! noBit
    exact hz (Nat.eq_of_testBit_eq fun j => by simp [noBit j])
  obtain ⟨a,ha⟩ := existsBit
  rw [pairRowBits_test, Bool.and_eq_true, decide_eq_true_eq] at ha
  have goodA := pairGood i a hi ha.1
  have absentA := missingPair i a hi ha.1 ha.2
  apply Bool.or_eq_true_iff.mpr
  right
  apply Nat.beq_eq.mpr
  change pairRowBits width mask i backward &&& forced = forced
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_land]
  cases hit : forced.testBit j
  · simp
  rw [Bool.and_true, pairRowBits_test, Bool.and_eq_true, decide_eq_true_eq]
  have hit' := hit
  rw [forcedPairColumns_test] at hit'
  obtain ⟨b,hb,hbit⟩ := List.any_eq_true.mp hit'
  rw [Bool.and_eq_true, decide_eq_true_eq] at hbit
  have hj := hbit.1
  have hb' : b < ps.length := List.mem_range.mp hb
  have goodB := pairGood b j hb' hj
  have absentB := missingPair b j hb' hj hbit.2
  obtain ⟨w, inBank, reversed⟩ := rectangular_reverse_required
    ⟨goodA.2.1,goodA.2.2.2⟩ ⟨goodB.2.1,goodB.2.2.2⟩ ⟨goodA.1,goodB.2.2.1⟩
    ⟨goodA.1,goodA.2.2.1⟩ ⟨goodB.1,goodB.2.2.1⟩ trace absentA absentB
  obtain ⟨v, member, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp inBank)
  refine ⟨hj, ?_⟩
  show (backwardCuts ws).testBit (i*width+j) = true
  rw [backwardCuts_test valid (layout i j hi hj)]
  exact List.any_eq_true.mpr ⟨v,member,by simp [reversed.1,reversed.2]⟩

end PEqualNP.Lease125030FastLower
