import RefinedSearch

namespace PEqualNP.Lease125030FastLower

theorem fastRefined_complete {M inverter target : Nat}
    {lanes : List (Nat × Nat)} {raw : List Nat}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (onlyInversion p.1 (inverter &&& p.1)) (target &&& p.1) (p.2 - 1) (avMOf raw p.1)) :
    let pairs := mkPairs M target (List.range NM)
    let input := listedInputs raw M
    ∀ (k : Nat) (seen : Bool) (s : St) (zs : List Nat),
      (s.ws.map W.tt).Nodup → (∀ w ∈ s.ws, WWF M pairs lanes w) →
      LaneInvOne inverter (avMOf raw) lanes k s.pz s.ws →
      livePor (bopM M) (onlyInversion M inverter) target s.ls zs (s.ws.map W.tt).toFinset →
      zs.length ≤ k → (∀ z ∈ zs, input.contains z = false) → zs.Nodup → (seen = true → inverter ∉ zs) →
      fastRefined raw lanes M target (M ^^^ target) (2 ^ pairs.length - 1)
        (packedGuard lanes.length) k seen s = true := by
  intro pairs input k
  let h := (pairRows M target).length
  let w := (pairColumns M target).length
  have hp := valid_mkPairs M target (List.range NM)
  induction k with
  | zero =>
    intro seen s zs hnd _ _ hpor hle _ _ _
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst zs
    obtain ⟨x, hw, hx⟩ := singleton_list_map hnd hpor
    simp [fastRefined, runRefined, isGoalW_eq, hw, hx]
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
        let legal := refinedChild input (projectedBank raw lanes) lanes g s
        let callback := fastRefined raw lanes M target (M ^^^ target) m g (k+2)
        have forward : refinedEntry h w m seen s = true := by
          unfold refinedEntry
          cases hn : seen
          · simpa only [hn, Bool.false_eq_true, ↓reduceIte] using
              inversionRectangle_complete hwf (livePor_to_trace hpor)
          · simp only [hn, ↓reduceIte]
            exact Nat.beq_eq.mpr (ncuts0_of_binary hp hwf (no_unary_trace (livePor_to_trace hpor) (used hn)))
        change refinedStep input (projectedBank raw lanes) lanes h w M target m g (k+2) callback seen s = true
        rw [refinedStep_eq]
        change (if refinedEntry h w m seen s then
          orB (isGoalW target s.ws) (orB
            ((b.filterMap legal).any (callback seen))
            (if seen then false else (u.filterMap legal).any (callback true))) else false) = true
        rw [ite_eq_left forward, orB_eq, orB_eq, Bool.or_eq_true, Bool.or_eq_true]
        by_cases ready : s.ws.map W.tt = [target]
        · left; simp [isGoalW_eq, ready]
        right
        obtain ⟨c, allowed, tail, splitTrace, fits, different, wValid, cInv, sources, cPor⟩ :=
          annotatedStep_sources hp hL_ok hnd hwf hinv hpor hle ready
        have noInput : input.contains c.ls = false := fresh c.ls (by simp [splitTrace])
        have tailFresh : ∀ z ∈ tail, input.contains z = false :=
          fun z hz => fresh z (by simp [splitTrace, hz])
        have tailDistinct : (c.ls :: tail).Nodup := splitTrace ▸ unrepeatable
        let base := tightenHead lanes c
        let c' := rebateHead (projectedBank raw lanes) s base
        have nameEq := tightened_rank lanes c
        have same := tightened_same lanes c
        have d' : (base.ws.map W.tt).Nodup := by simpa only [base, same] using different
        have w' := tightened_valid wValid
        have por' : livePor (bopM M) (onlyInversion M inverter) target base.ls tail (base.ws.map W.tt).toFinset := by
          simpa only [base, nameEq, same] using cPor
        have g32 := (laneVal_guard_iff lanes.length c.pz cInv.1).mp
          (laneInv_guard_one hL_ok different wValid cInv (livePor_to_trace cPor) fits)
        have baseInv := tightened_laneInv_one wValid cInv g32
        have baseReady := laneInv_guard_one hL_ok d' w' baseInv (livePor_to_trace por') fits
        have base32 := (laneVal_guard_iff lanes.length base.pz baseInv.1).mp baseReady
        have foundSources : ∀ v ∈ base.ws, v.tt = base.ls ∨ v.tt ∈ s.ws.map W.tt := by
          intro v hv
          have hmap : v.tt ∈ c.ws.map W.tt := same ▸ List.mem_map_of_mem hv
          obtain ⟨x, hx, word⟩ := List.mem_map.mp hmap
          rw [← word]
          exact nameEq ▸ sources x hx
        have inv' := rebateHead_sound hwf w' hinv baseInv base32 foundSources
        have ready' : Nat.beq (Nat.land c'.pz g) g = true := Nat.beq_eq.mpr
          (by simpa only [land_eq] using laneInv_guard_one hL_ok d' w' inv' (livePor_to_trace por') fits)
        have baseKeeps : tightenedChild input lanes g c = some base := by
          have baseOk : Nat.beq (Nat.land base.pz g) g = true :=
            Nat.beq_eq.mpr (by simpa only [land_eq] using baseReady)
          simp only [tightenedChild, noInput, Bool.false_eq_true, ↓reduceIte]
          change (if Nat.beq (Nat.land base.pz g) g then some base else none) = some base
          rw [ite_eq_left baseOk]
        have keep : legal c = some c' := by
          simp only [legal, refinedChild, baseKeeps, Option.bind_some]
          change (if Nat.beq (Nat.land c'.pz g) g then some c' else none) = some c'
          rw [ite_eq_left ready']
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
