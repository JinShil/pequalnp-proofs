import AnnotatedStep
import TightBank

namespace PEqualNP.Lease125030FastLower

lemma ncuts0_of_binary {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (fun _ => ∅) target zs (ws.map W.tt).toFinset) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) (by intro a z hz; simp at hz) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr

def reachOne (raw : List Nat) (lanes : List (Nat × Nat))
    (cell target ngoal pairs guard : Nat) : Nat → Bool → St → Bool :=
  Nat.rec (motive := fun _ => Bool → St → Bool)
    (fun _ s => isGoalW target s.ws) (fun k previous =>
    Nat.rec (motive := fun _ => Bool → St → Bool)
      (fun _ s => reach1W target ngoal s.ws) (fun r _ =>
      Nat.rec (motive := fun _ => Bool → St → Bool)
        (fun _ s => reach2W cell target ngoal s.ws) (fun _ _ seen s =>
          if !seen || Nat.beq (ncuts false s.ws) pairs then
            let legal := tightenedChild raw lanes guard
            orB (isGoalW target s.ws) (orB
              ((binaryKids cell pairs guard k s).filterMap legal |>.any (previous seen))
              (if seen then false else (unaryKids cell pairs guard k s).filterMap legal |>.any (previous true)))
          else false) r) k)

theorem reachOne_complete {M inverter target : Nat} {avM_fn : Nat → Finset Nat}
    {pairs lanes : List (Nat × Nat)} {raw : List Nat}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k : Nat) (seen : Bool) (s : St) (zs : List Nat),
      (s.ws.map W.tt).Nodup → (∀ w ∈ s.ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes k s.pz s.ws →
      livePor (bopM M) (onlyInversion M inverter) target s.ls zs (s.ws.map W.tt).toFinset →
      zs.length ≤ k → (∀ z ∈ zs, raw.contains z = false) → zs.Nodup → (seen = true → inverter ∉ zs) →
      reachOne raw lanes M target (M ^^^ target) (2 ^ pairs.length - 1)
        (packedGuard lanes.length) k seen s = true := by
  intro k; induction k with
  | zero =>
    intro seen s zs hnd _ _ hpor hle _ _ _
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst zs
    obtain ⟨x, hw, hx⟩ := singleton_list_map hnd hpor
    simp [reachOne, isGoalW_eq, hw, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro seen s zs hnd _ _ hpor hle _ _ _
      exact reach1W_complete hnd (broaden_trace (livePor_to_trace hpor)) hle
    | succ k =>
      cases k with
      | zero =>
        intro seen s zs hnd hwf _ hpor hle _ _ _
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1
          (broaden_trace (livePor_to_trace hpor)) hle
      | succ k =>
        intro seen s zs hnd hwf hinv hpor hle fresh unrepeatable used
        let g := packedGuard lanes.length
        let m := 2 ^ pairs.length - 1
        let b := binaryKids M m g (k+2) s
        let u := unaryKids M m g (k+2) s
        let legal := tightenedChild raw lanes g
        let callback := reachOne raw lanes M target (M ^^^ target) m g (k+2)
        have forward : (!seen || Nat.beq (ncuts false s.ws) m) = true := by
          cases hn : seen
          · rfl
          · simp only [Bool.not_true, Bool.false_or]
            exact Nat.beq_eq.mpr (ncuts0_of_binary hp hwf (no_unary_trace (livePor_to_trace hpor) (used hn)))
        change (if !seen || Nat.beq (ncuts false s.ws) m then
          orB (isGoalW target s.ws) (orB
            ((b.filterMap legal).any (callback seen))
            (if seen then false else (u.filterMap legal).any (callback true))) else false) = true
        rw [ite_eq_left forward, orB_eq, orB_eq, Bool.or_eq_true, Bool.or_eq_true]
        by_cases ready : s.ws.map W.tt = [target]
        · left; simp [isGoalW_eq, ready]
        right
        obtain ⟨c, allowed, tail, splitTrace, fits, different, wValid, cInv, cPor⟩ :=
          annotatedStep hp hL_ok hnd hwf hinv hpor hle ready
        have noInput : raw.contains c.ls = false := fresh c.ls (by simp [splitTrace])
        have tailFresh : ∀ z ∈ tail, raw.contains z = false :=
          fun z hz => fresh z (by simp [splitTrace, hz])
        have tailDistinct : (c.ls :: tail).Nodup := splitTrace ▸ unrepeatable
        let c' := tightenHead lanes c
        have nameEq := tightened_rank lanes c
        have same := tightened_same lanes c
        have d' : (c'.ws.map W.tt).Nodup := by simpa only [c', same] using different
        have w' := tightened_valid wValid
        have por' : livePor (bopM M) (onlyInversion M inverter) target c'.ls tail (c'.ws.map W.tt).toFinset := by
          simpa only [c', nameEq, same] using cPor
        have g32 := (laneVal_guard_iff lanes.length c.pz cInv.1).mp
          (laneInv_guard hL_ok different wValid cInv (broaden_trace (livePor_to_trace cPor)) fits)
        have inv' := tightened_laneInv wValid cInv g32
        have ready' : Nat.beq (Nat.land c'.pz g) g = true := Nat.beq_eq.mpr
          (by simpa only [land_eq] using
            laneInv_guard hL_ok d' w' inv' (broaden_trace (livePor_to_trace por')) fits)
        have keep : legal c = some c' := by simp only [legal, tightenedChild, c', noInput,
          Bool.false_eq_true, ↓reduceIte, ready']
        rcases allowed with isBinary | ⟨isUnary, computes⟩
        · left
          apply List.any_eq_true.mpr
          exact ⟨c', List.mem_filterMap.mpr ⟨c,isBinary,keep⟩, ih seen c' tail d' w' inv' por' fits
            tailFresh (List.nodup_cons.mp tailDistinct).2 (fun h hm => used h (by simp [splitTrace, hm]))⟩
        · right
          have notUsed : seen = false := Bool.eq_false_iff.mpr
            (fun h => used h (by simp [splitTrace, computes]))
          rw [ite_eq_right (by simp [notUsed])]
          apply List.any_eq_true.mpr
          exact ⟨c', List.mem_filterMap.mpr ⟨c,isUnary,keep⟩, ih true c' tail d' w' inv' por' fits
            tailFresh (List.nodup_cons.mp tailDistinct).2
            (fun _ => by simpa only [computes] using (List.nodup_cons.mp tailDistinct).1)⟩

end PEqualNP.Lease125030FastLower
