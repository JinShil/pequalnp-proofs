import RefinedComplete
import OneSymmetricProof

namespace PEqualNP.Lease125030FastLower

def reachRootRefined (swaps : List CellSwaps) (raw : List Nat) (lanes : List (Nat × Nat))
    (cell target ngoal pairs guard k : Nat) (s : St) : Bool :=
  match k with
  | 0 | 1 | 2 => fastRefined raw lanes cell target ngoal pairs guard k false s
  | n+3 =>
      (minimumRoot swaps s && isGoalW target s.ws) ||
      (symmetricOneKids swaps (listedInputs raw cell) lanes cell pairs guard (n+2) s).any
        (fun c => fastRefined raw lanes cell target ngoal pairs guard (n+2) c.1 c.2)

theorem reachRootRefined_complete {M target k inverter : Nat}
    {pairs lanes : List (Nat × Nat)} {bank : Finset Nat} {swaps : List CellSwaps}
    {raw : List Nat} {s : St} {zs : List Nat}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (pairLayout : pairs = mkPairs M target (List.range NM))
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (onlyInversion p.1 (inverter &&& p.1)) (target &&& p.1)
        (p.2 - 1) (avMOf raw p.1))
    (hSwaps : ∀ sw ∈ swaps, ∃ f : MaskSymmetry M target bank, f.swaps = sw)
    (weightMin : ∀ f : MaskSymmetry M target bank,
      bankWeight (bankOf s) ≤ bankWeight ((bankOf s).image (permGateWord f.swaps)))
    (headMin : match zs with
      | [] => True
      | z :: _ => ∀ f : MaskSymmetry M target bank, (bankOf s).image (permGateWord f.swaps) = bankOf s →
          z ≤ permGateWord f.swaps z)
    (hnd : (s.ws.map W.tt).Nodup) (hwf : ∀ w ∈ s.ws, WWF M pairs lanes w)
    (hinv : LaneInvOne inverter (avMOf raw) lanes k s.pz s.ws)
    (hpor : livePor (bopM M) (onlyInversion M inverter) target s.ls zs (bankOf s))
    (hle : zs.length ≤ k) (fresh : ∀ z ∈ zs, (listedInputs raw M).contains z = false) (uniq : zs.Nodup) :
    reachRootRefined swaps raw lanes M target (M ^^^ target) (2 ^ pairs.length - 1)
      (packedGuard lanes.length) k s = true := by
  have weightOk : minimumRoot swaps s = true := by
    apply List.all_eq_true.mpr
    intro sw member
    obtain ⟨f,rfl⟩ := hSwaps sw member
    exact Nat.ble_eq.mpr (weightMin f)
  have complete (k : Nat) (seen : Bool) (s : St) (zs : List Nat)
      (distinct : (s.ws.map W.tt).Nodup) (wvalid : ∀ w ∈ s.ws, WWF M pairs lanes w)
      (inv : LaneInvOne inverter (avMOf raw) lanes k s.pz s.ws)
      (tr : livePor (bopM M) (onlyInversion M inverter) target s.ls zs (s.ws.map W.tt).toFinset)
      (fits : zs.length ≤ k) (fresh : ∀ z ∈ zs, (listedInputs raw M).contains z = false)
      (unique : zs.Nodup) (used : seen = true → inverter ∉ zs) :
      fastRefined raw lanes M target (M ^^^ target) (2^pairs.length-1) (packedGuard lanes.length) k seen s = true := by
    rw [pairLayout] at wvalid ⊢
    exact fastRefined_complete ht0 ht1 hL_ok k seen s zs distinct wvalid inv tr fits fresh unique used
  have basic := complete k false s zs hnd hwf hinv hpor hle fresh uniq (by simp)
  cases k with
  | zero => simpa [reachRootRefined] using basic
  | succ k =>
    cases k with
    | zero => simpa [reachRootRefined] using basic
    | succ k =>
      cases k with
      | zero => simpa [reachRootRefined] using basic
      | succ k =>
        let g := packedGuard lanes.length
        let m := 2 ^ pairs.length - 1
        let legal := tightenedChild (listedInputs raw M) lanes g
        let refineKids := symmetricOneKids swaps (listedInputs raw M) lanes M m g (k+2) s
        let good (c : Bool × St) :=
          fastRefined raw lanes M target (M ^^^ target) m g (k+2) c.1 c.2
        change ((minimumRoot swaps s && isGoalW target s.ws) || refineKids.any good) = true
        rw [weightOk, Bool.true_and, Bool.or_eq_true]
        by_cases ready : s.ws.map W.tt = [target]
        · left; simp [isGoalW_eq, ready]
        right
        rw [List.any_eq_true]
        obtain ⟨c, allowed, tail, splitTrace, fits, different, wValid, cInv, cPor⟩ :=
          annotatedStep_one_lane hp hL_ok hnd hwf hinv hpor hle ready
        have preferred : preferredFirst (rootStabilizers swaps s) c.ls = true := by
          apply List.all_eq_true.mpr
          intro sw member
          have hentry := List.mem_filter.mp member
          obtain ⟨f, rfl⟩ := hSwaps sw hentry.1
          have fixes : (bankOf s).image (permGateWord f.swaps) = bankOf s :=
            of_decide_eq_true hentry.2
          rw [splitTrace] at headMin
          exact Nat.ble_eq.mpr (headMin f fixes)
        have noInput : (listedInputs raw M).contains c.ls = false := fresh c.ls (by simp [splitTrace])
        have tailFresh : ∀ z ∈ tail, (listedInputs raw M).contains z = false :=
          fun z hz => fresh z (by simp [splitTrace, hz])
        have tailDistinct : (c.ls :: tail).Nodup := splitTrace ▸ uniq
        let c' := tightenHead lanes c
        have nameEq := tightened_rank lanes c
        have same := tightened_same lanes c
        have d' : (c'.ws.map W.tt).Nodup := by simpa only [c', same] using different
        have w' := tightened_valid wValid
        have por' : livePor (bopM M) (onlyInversion M inverter) target c'.ls tail (c'.ws.map W.tt).toFinset := by
          simpa only [c', nameEq, same] using cPor
        have g32 := (laneVal_guard_iff lanes.length c.pz cInv.1).mp
          (laneInv_guard_one hL_ok different wValid cInv (livePor_to_trace cPor) fits)
        have inv' := tightened_laneInv_one wValid cInv g32
        have ready' : Nat.beq (Nat.land c'.pz g) g = true := Nat.beq_eq.mpr
          (by simpa only [land_eq] using
            laneInv_guard_one hL_ok d' w' inv' (livePor_to_trace por') fits)
        have keep : legal c = some c' := by simp only [legal, tightenedChild, c', noInput,
          Bool.false_eq_true, ↓reduceIte, ready']
        have preferred' : preferredFirst (rootStabilizers swaps s) c'.ls = true := nameEq ▸ preferred
        have locate (mode : Bool) (memb : (mode, c') ∈ oneKids (listedInputs raw M) lanes M m g (k+2) (false,s)) :
            (mode, c') ∈ refineKids := by
          unfold refineKids symmetricOneKids
          rw [ite_eq_left weightOk]
          exact List.mem_filter.mpr ⟨memb, preferred'⟩
        have reaches (mode : Bool) (allowedInv : mode = true → inverter ∉ tail) :
            good (mode,c') = true := by
          unfold good
          exact complete (k+2) mode c' tail d' w' inv'
            por' fits tailFresh (List.nodup_cons.mp tailDistinct).2 allowedInv
        have rootMoves : oneKids (listedInputs raw M) lanes M m g (k+2) (false,s) =
          ((binaryKids M m g (k+2) s).filterMap legal).map (fun b => (false,b)) ++
          ((unaryKids M m g (k+2) s).filterMap legal).map (fun b => (true,b)) := rfl
        rcases allowed with fromBinary | ⟨fromUnary, isInv⟩
        · refine ⟨(false,c'), locate false ?_, reaches false (by simp)⟩
          rw [rootMoves]
          exact List.mem_append_left _ (List.mem_map.mpr ⟨c', List.mem_filterMap.mpr ⟨c,fromBinary,keep⟩, rfl⟩)
        · refine ⟨(true,c'), locate true ?_, reaches true ?_⟩
          · rw [rootMoves]
            exact List.mem_append_right _ (List.mem_map.mpr ⟨c', List.mem_filterMap.mpr ⟨c,fromUnary,keep⟩, rfl⟩)
          · intro _
            simpa only [isInv] using (List.nodup_cons.mp tailDistinct).1


theorem prove_submat_refined {raw : List Nat} {swaps : List CellSwaps} {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNodeOf raw M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefuteOneOf raw p.1 (p.2 - 1))
    (hSwaps : ∀ sw ∈ swaps, ∃ f : MaskSymmetry M target (avMOf raw M), f.swaps = sw)
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !reachRootRefined swaps raw lanes M target ngoal m60 guard K s) = true) :
    SubRefuteOneOf raw M K := by
  intro originalInversion hb
  unfold checkNodeOf at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK11⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  rw [← ht_eq] at hb
  obtain ⟨inverter, zs, S, hzs_le, hS_sub, hpor, hNotRepeat, hNoRaw, hWeight, hHead⟩ :=
    min_symmetric_trace_one ⟨originalInversion, hb⟩
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (onlyInversion p.1 (inverter &&& p.1)) (target &&& p.1) (p.2 - 1) ((avMOf raw) p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp (inverter &&& p.1)
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMOf, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (onlyInversion M inverter) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := broaden_trace (livePor_to_trace hpor')
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega) hL_bnd
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInvOne inverter (avMOf raw) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, (avMOf raw) (lanes.getD idx (0, 0)).1, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have actualTrace := livePor_to_trace hpor'
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]; exact laneInv_guard_one hL_props hl_nd hwf_l hinv_l actualTrace hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hl_root : l ∈ inpw.sublists.filter (okRoot m60 guard binit K) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  have unused : ∀ z ∈ zs, (listedInputs raw M).contains z = false := by
    intro z hz
    apply Bool.eq_false_iff.mpr
    intro present
    exact hNoRaw z hz (listedInputs_member (List.contains_iff_mem.mp present))
  have bankEq : bankOf ⟨0,binit - sumC l,l⟩ = S := hl_fs
  have h1 := reachRootRefined_complete (s := ⟨0,binit - sumC l,l⟩) ht0 ht1 rfl hpairs hL_props hSwaps
    (by simpa only [bankEq] using hWeight) (by cases zs <;> simpa only [bankEq] using hHead)
    hl_nd hwf_l hinv_l hpor' hzs_le unused hNotRepeat
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !reachRootRefined swaps raw lanes M target ngoal m60 guard K ⟨0, binit - sumC l, l⟩ = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2

theorem expandRefined (swaps : List CellSwaps) (raw : List Nat) (lanes : List (Nat × Nat))
    (cell target ngoal pairs guard k : Nat) (roots : List St)
    (noGoal : roots.all (fun s => !(minimumRoot swaps s && isGoalW target s.ws)) = true)
    (children : (roots.flatMap (symmetricOneKids swaps (listedInputs raw cell) lanes cell pairs guard (k+2))).all
      (fun c => !fastRefined raw lanes cell target ngoal pairs guard (k+2) c.1 c.2) = true) :
    roots.all (fun s => !reachRootRefined swaps raw lanes cell target ngoal pairs guard (k+3) s) = true := by
  rw [List.all_eq_true]
  intro s hs
  change (Bool.not ((minimumRoot swaps s && isGoalW target s.ws) ||
    (symmetricOneKids swaps (listedInputs raw cell) lanes cell pairs guard (k+2) s).any
      (fun c => fastRefined raw lanes cell target ngoal pairs guard (k+2) c.1 c.2))) = true
  rw [Bool.not_eq_true', Bool.or_eq_false_iff]
  refine ⟨by simpa only [Bool.not_eq_true'] using List.all_eq_true.mp noGoal s hs, ?_⟩
  cases yes : (symmetricOneKids swaps (listedInputs raw cell) lanes cell pairs guard (k+2) s).any
      (fun c => fastRefined raw lanes cell target ngoal pairs guard (k+2) c.1 c.2)
  · rfl
  · obtain ⟨c, hc, result⟩ := List.any_eq_true.mp yes
    have impossible := List.all_eq_true.mp children c (List.mem_flatMap.mpr ⟨s,hs,hc⟩)
    simp [result] at impossible


end PEqualNP.Lease125030FastLower
