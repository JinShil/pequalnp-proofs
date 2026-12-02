import RecordedStep
import TightInvariant
import FreshTrace

namespace PEqualNP.Lease125030FastLower

lemma tightened_rank (lanes : List (Nat × Nat)) (s : St) :
    (tightenHead lanes s).ls = s.ls := by
  rcases s with ⟨rank, allowance, wires⟩
  cases wires <;> rfl

theorem reachTight_complete {M target : Nat} {avM_fn : Nat → Finset Nat}
    {pairs lanes : List (Nat × Nat)} {raw : List Nat}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : Nat) (zs : List Nat) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes k pz ws →
      livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k → (∀ z ∈ zs, raw.contains z = false) →
      reachTight raw lanes M target (M ^^^ target) (2 ^ pairs.length - 1)
        (packedGuard lanes.length) k ⟨ls,pz,ws⟩ = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle _
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst zs
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [reachTight, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle _
      exact reach1W_complete hnd (livePor_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle _
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle fresh
        let g := packedGuard lanes.length
        let m := 2 ^ pairs.length - 1
        let next (rank balance : Nat) (wires : List W) :=
          if raw.contains rank then false else
            let s := tightenHead lanes ⟨rank,balance,wires⟩
            if Nat.beq (Nat.land s.pz g) g then
              reachTight raw lanes M target (M ^^^ target) m g (k+2) s
            else false
        change stepF M target m g (k + 2) next ls pz ws = true
        rw [stepF_eq M target m g (k+2) next ⟨ls,pz,ws⟩, Bool.or_eq_true]
        by_cases ready : ws.map W.tt = [target]
        · left; simp [isGoalW_eq, ready]
        · right
          rw [List.any_eq_true]
          obtain ⟨c, allowed, tail, splitTrace, fits, different, wValid, cInv, cPor⟩ :=
            step_kidsL_record hp hL_ok hnd hwf hinv hpor hle ready
          refine ⟨c, allowed, ?_⟩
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
          have found := ih c'.ls c'.pz tail c'.ws d' w' inv' por' fits tailFresh
          have hstate : (⟨c.ls,c.pz,c.ws⟩ : St) = c := by cases c; rfl
          simpa only [next, noInput, Bool.false_eq_true, ↓reduceIte, hstate, c', ready', m, g] using found

def listedInputs (raw : List Nat) (mask : Nat) : List Nat :=
  (raw.map (· &&& mask)).filter (fun w => w != 0 && w != mask)

lemma listedInputs_member {raw : List Nat} {mask x : Nat}
    (member : x ∈ listedInputs raw mask) : x ∈ avMOf raw mask := by
  simp [listedInputs, avMOf] at member ⊢
  tauto

end PEqualNP.Lease125030FastLower
