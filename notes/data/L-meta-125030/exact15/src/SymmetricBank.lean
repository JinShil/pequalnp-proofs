import RootSymmetry
import TightCompleteness

namespace PEqualNP.Lease125030FastLower

abbrev CellSwaps := List (Nat × Nat)

def bankOf (s : St) : Finset Nat := (s.ws.map W.tt).toFinset

def minimumRoot (swaps : List CellSwaps) (s : St) : Bool :=
  let bank := bankOf s
  swaps.all (fun sw => Nat.ble (bankWeight bank) (bankWeight (bank.image (permGateWord sw))))

def rootStabilizers (swaps : List CellSwaps) (s : St) : List CellSwaps :=
  let bank := bankOf s
  swaps.filter (fun sw => decide (bank.image (permGateWord sw) = bank))

def preferredFirst (swaps : List CellSwaps) (z : Nat) : Bool :=
  swaps.all (fun sw => Nat.ble z (permGateWord sw z))

def reachSymmetricRoot (swaps : List CellSwaps) (raw : List Nat)
    (lanes : List (Nat × Nat)) (cell target ngoal pairs guard : Nat) (k : Nat) (s : St) : Bool :=
  if minimumRoot swaps s then
    match k with
    | 0 | 1 | 2 => reachTight raw lanes cell target ngoal pairs guard k s
    | remain+3 =>
      let fixed := rootStabilizers swaps s
      stepF cell target pairs guard (remain+2) (fun ls pz ws =>
        if preferredFirst fixed ls && !raw.contains ls then
          let c := tightenHead lanes ⟨ls,pz,ws⟩
          if Nat.beq (Nat.land c.pz guard) guard then
            reachTight raw lanes cell target ngoal pairs guard (remain+2) c
          else false
        else false) s.ls s.pz s.ws
  else false

theorem reachSymmetricRoot_complete {M target k : Nat} {avM_fn : Nat → Finset Nat}
    {pairs lanes : List (Nat × Nat)} {bank : Finset Nat} {swaps : List CellSwaps}
    {raw : List Nat} {s : St} {zs : List Nat}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    (hSwaps : ∀ sw ∈ swaps, ∃ f : MaskSymmetry M target bank, f.swaps = sw)
    (weightMin : ∀ f : MaskSymmetry M target bank,
      bankWeight (bankOf s) ≤ bankWeight ((bankOf s).image (permGateWord f.swaps)))
    (headMin : match zs with
      | [] => True
      | z :: _ => ∀ f : MaskSymmetry M target bank, (bankOf s).image (permGateWord f.swaps) = bankOf s →
          z ≤ permGateWord f.swaps z)
    (hnd : (s.ws.map W.tt).Nodup) (hwf : ∀ w ∈ s.ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes k s.pz s.ws)
    (hpor : livePor (bopM M) (uopM M) target s.ls zs (bankOf s))
    (hle : zs.length ≤ k) (fresh : ∀ z ∈ zs, raw.contains z = false) :
    reachSymmetricRoot swaps raw lanes M target (M ^^^ target) (2 ^ pairs.length - 1)
      (packedGuard lanes.length) k s = true := by
  have weightOk : minimumRoot swaps s = true := by
    apply List.all_eq_true.mpr
    intro sw member
    obtain ⟨f,rfl⟩ := hSwaps sw member
    exact Nat.ble_eq.mpr (weightMin f)
  unfold reachSymmetricRoot
  rw [ite_eq_left weightOk]
  have basic := reachTight_complete ht0 ht1 hp hL_ok k s.ls s.pz zs s.ws hnd hwf hinv hpor hle fresh
  cases k with
  | zero => cases s; exact basic
  | succ k =>
    cases k with
    | zero => cases s; exact basic
    | succ k =>
      cases k with
      | zero => cases s; exact basic
      | succ k =>
        let g := packedGuard lanes.length
        let m := 2 ^ pairs.length - 1
        let next (rank balance : Nat) (wires : List W) :=
          if preferredFirst (rootStabilizers swaps s) rank && !raw.contains rank then
            let c := tightenHead lanes ⟨rank,balance,wires⟩
            if Nat.beq (Nat.land c.pz g) g then
              reachTight raw lanes M target (M ^^^ target) m g (k+2) c
            else false
          else false
        change stepF M target m g (k + 2) next s.ls s.pz s.ws = true
        rw [stepF_eq M target m g (k+2) next s, Bool.or_eq_true]
        by_cases ready : s.ws.map W.tt = [target]
        · left; simp [isGoalW_eq, ready]
        · right
          rw [List.any_eq_true]
          obtain ⟨c, allowed, tail, splitTrace, fits, different, wValid, cInv, cPor⟩ :=
            step_kidsL_record hp hL_ok hnd hwf hinv hpor hle ready
          refine ⟨c, allowed, ?_⟩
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
          let c' := tightenHead lanes c
          have nameEq := tightened_rank lanes c
          have same := tightened_same lanes c
          have d' : (c'.ws.map W.tt).Nodup := by simpa only [c', same] using different
          have w' := tightened_valid wValid
          have por' : livePor (bopM M) (uopM M) target c'.ls tail (c'.ws.map W.tt).toFinset := by
            simpa only [c', nameEq, same] using cPor
          have g32 := (laneVal_guard_iff lanes.length c.pz cInv.1).mp
            (laneInv_guard hL_ok different wValid cInv (livePor_to_trace cPor) fits)
          have inv' := tightened_laneInv wValid cInv g32
          have ready' : Nat.beq (Nat.land c'.pz g) g = true := Nat.beq_eq.mpr
            (by simpa only [land_eq] using
              laneInv_guard hL_ok d' w' inv' (livePor_to_trace por') fits)
          have found := reachTight_complete ht0 ht1 hp hL_ok (k+2) c'.ls c'.pz tail c'.ws
            d' w' inv' por' fits tailFresh
          have hstate : (⟨c.ls,c.pz,c.ws⟩ : St) = c := by cases c; rfl
          simpa only [next, preferred, noInput, Bool.not_false, Bool.and_self, ↓reduceIte, hstate,
            c', ready', m, g] using found

end PEqualNP.Lease125030FastLower
