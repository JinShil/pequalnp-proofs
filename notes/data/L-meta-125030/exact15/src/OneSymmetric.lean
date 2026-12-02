import OneAllBanks
import OneFast
import SymmetricBank

namespace PEqualNP.Lease125030FastLower

def symmetricOneKids (swaps : List CellSwaps) (raw : List Nat) (lanes : List (Nat × Nat))
    (cell pairs guard budget : Nat) (s : St) : List (Bool × St) :=
  if minimumRoot swaps s then
    (oneKids raw lanes cell pairs guard budget (false,s)).filter
      (fun child => preferredFirst (rootStabilizers swaps s) child.2.ls)
  else []

def reachRootOne (swaps : List CellSwaps) (raw : List Nat) (lanes : List (Nat × Nat))
    (cell target ngoal pairs guard k : Nat) (s : St) : Bool :=
  match k with
  | 0 | 1 | 2 => fastReachOne raw lanes cell target ngoal pairs guard k false s
  | n+3 =>
      (minimumRoot swaps s && isGoalW target s.ws) ||
      (symmetricOneKids swaps raw lanes cell pairs guard (n+2) s).any
        (fun c => fastReachOne raw lanes cell target ngoal pairs guard (n+2) c.1 c.2)

theorem reachRootOne_complete {M target k inverter : Nat} {avM_fn : Nat → Finset Nat}
    {pairs lanes : List (Nat × Nat)} {bank : Finset Nat} {swaps : List CellSwaps}
    {raw : List Nat} {s : St} {zs : List Nat}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (onlyInversion p.1 (inverter &&& p.1)) (target &&& p.1)
        (p.2 - 1) (avM_fn p.1))
    (hSwaps : ∀ sw ∈ swaps, ∃ f : MaskSymmetry M target bank, f.swaps = sw)
    (weightMin : ∀ f : MaskSymmetry M target bank,
      bankWeight (bankOf s) ≤ bankWeight ((bankOf s).image (permGateWord f.swaps)))
    (headMin : match zs with
      | [] => True
      | z :: _ => ∀ f : MaskSymmetry M target bank, (bankOf s).image (permGateWord f.swaps) = bankOf s →
          z ≤ permGateWord f.swaps z)
    (hnd : (s.ws.map W.tt).Nodup) (hwf : ∀ w ∈ s.ws, WWF M pairs lanes w)
    (hinv : LaneInvOne inverter avM_fn lanes k s.pz s.ws)
    (hpor : livePor (bopM M) (onlyInversion M inverter) target s.ls zs (bankOf s))
    (hle : zs.length ≤ k) (fresh : ∀ z ∈ zs, raw.contains z = false) (uniq : zs.Nodup) :
    reachRootOne swaps raw lanes M target (M ^^^ target) (2 ^ pairs.length - 1)
      (packedGuard lanes.length) k s = true := by
  have weightOk : minimumRoot swaps s = true := by
    apply List.all_eq_true.mpr
    intro sw member
    obtain ⟨f,rfl⟩ := hSwaps sw member
    exact Nat.ble_eq.mpr (weightMin f)
  have basic := reachOne_complete_lane ht0 ht1 hp hL_ok k false s zs hnd hwf hinv
    hpor hle fresh uniq (by simp)
  cases k with
  | zero => simpa [reachRootOne, fastReachOne_eq] using basic
  | succ k =>
    cases k with
    | zero => simpa [reachRootOne, fastReachOne_eq] using basic
    | succ k =>
      cases k with
      | zero => simpa [reachRootOne, fastReachOne_eq] using basic
      | succ k =>
        let g := packedGuard lanes.length
        let m := 2 ^ pairs.length - 1
        let legal := tightenedChild raw lanes g
        let refineKids := symmetricOneKids swaps raw lanes M m g (k+2) s
        let good (c : Bool × St) :=
          fastReachOne raw lanes M target (M ^^^ target) m g (k+2) c.1 c.2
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
        have noInput : raw.contains c.ls = false := fresh c.ls (by simp [splitTrace])
        have tailFresh : ∀ z ∈ tail, raw.contains z = false :=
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
        have locate (mode : Bool) (memb : (mode, c') ∈ oneKids raw lanes M m g (k+2) (false,s)) :
            (mode, c') ∈ refineKids := by
          unfold refineKids symmetricOneKids
          rw [ite_eq_left weightOk]
          exact List.mem_filter.mpr ⟨memb, preferred'⟩
        have reaches (mode : Bool) (allowedInv : mode = true → inverter ∉ tail) :
            good (mode,c') = true := by
          unfold good
          rw [fastReachOne_eq]
          exact reachOne_complete_lane ht0 ht1 hp hL_ok (k+2) mode c' tail d' w' inv'
            por' fits tailFresh (List.nodup_cons.mp tailDistinct).2 allowedInv
        have rootMoves : oneKids raw lanes M m g (k+2) (false,s) =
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


end PEqualNP.Lease125030FastLower
