import ProjectionWaste
import OneSources

namespace PEqualNP.Lease125030FastLower

def packFlags (f : Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, i => (if f i then 1 else 0) + 64 * packFlags f n (i+1)

lemma packFlags_small (f : Nat → Bool) (n i : Nat) : packFlags f n i < 64^n := by
  induction n generalizing i with
  | zero => simp [packFlags]
  | succ n ih =>
    rw [packFlags, Nat.pow_succ, Nat.mul_comm (64^n) 64]
    have h := ih (i+1)
    split <;> omega

lemma laneVal_flags (f : Nat → Bool) (n i l : Nat) (hl : l < n) :
    laneVal (packFlags f n i) l = if f (i+l) then 1 else 0 := by
  induction n generalizing i l with
  | zero => omega
  | succ n ih =>
    rw [packFlags]
    cases l with
    | zero =>
      rw [laneVal_zero, Nat.add_zero]
      have h (v : Nat) (hv : v < 64) :
          (v + 64 * packFlags f n (i+1)) % 64 = v := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
      exact h _ (by split <;> decide)
    | succ l =>
      rw [laneVal_succ]
      have h (v : Nat) (hv : v < 64) :
          (v + 64 * packFlags f n (i+1)) / 64 = packFlags f n (i+1) := by
        rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hv, Nat.zero_add]
      rw [h _ (by split <;> decide), ih (i+1) l (by omega), show i + (l+1) = i+1+l by omega]

def projectedBank (raw : List Nat) (lanes : List (Nat × Nat)) : List (Nat × List Nat) :=
  lanes.map (fun p => (p.1, listedInputs raw p.1))

lemma projectedBank_get (raw : List Nat) (lanes : List (Nat × Nat)) {i : Nat} (hi : i < lanes.length) :
    (projectedBank raw lanes).getD i (0,[]) =
      ((lanes.getD i (0,0)).1, listedInputs raw (lanes.getD i (0,0)).1) := by
  simp only [projectedBank, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some, Option.getD_some]

def gateRebate (projections : List (Nat × List Nat)) (parent child : St) : Nat :=
  if Nat.ble (lenW parent.ws) 63 && Nat.ble (lenW child.ws) 63 then
    stT (sumC parent.ws) fun oldFlat =>
    stT (sumC child.ws) fun newFlat =>
    packFlags (fun i =>
      let portion := projections.getD i (0,[])
      let w := Nat.land child.ls portion.1
      (Nat.beq (laneVal parent.pz i + laneVal oldFlat i) (laneVal child.pz i + laneVal newFlat i)) &&
        (Nat.beq w 0 || Nat.beq w portion.1 || portion.2.contains w)) projections.length 0
  else 0

def rebateHead (projections : List (Nat × List Nat)) (parent child : St) : St :=
  { child with pz := Nat.sub child.pz (gateRebate projections parent child) }

theorem rebateHead_sound {raw : List Nat} {M inverter k : Nat}
    {pairs lanes : List (Nat × Nat)} {parent child : St}
    (old : ∀ w ∈ parent.ws, WWF M pairs lanes w)
    (new : ∀ w ∈ child.ws, WWF M pairs lanes w)
    (previous : LaneInvOne inverter (avMOf raw) lanes (k+1) parent.pz parent.ws)
    (after : LaneInvOne inverter (avMOf raw) lanes k child.pz child.ws)
    (h32 : ∀ i < lanes.length, 32 ≤ laneVal child.pz i)
    (sources : ∀ w ∈ child.ws, w.tt = child.ls ∨ w.tt ∈ parent.ws.map W.tt) :
    LaneInvOne inverter (avMOf raw) lanes k (rebateHead (projectedBank raw lanes) parent child).pz child.ws := by
  unfold rebateHead gateRebate
  change LaneInvOne inverter (avMOf raw) lanes k
    (Nat.sub child.pz (if Nat.ble (lenW parent.ws) 63 && Nat.ble (lenW child.ws) 63 then _ else 0)) child.ws
  split
  · rename_i hSizes
    simp only [stT_eq]
    let test (i : Nat) :=
      let portion := (projectedBank raw lanes).getD i (0,[])
      let w := Nat.land child.ls portion.1
      (Nat.beq (laneVal parent.pz i + laneVal (sumC parent.ws) i)
        (laneVal child.pz i + laneVal (sumC child.ws) i)) &&
        (Nat.beq w 0 || Nat.beq w portion.1 || portion.2.contains w)
    change LaneInvOne inverter (avMOf raw) lanes k
      (child.pz - packFlags test (projectedBank raw lanes).length 0) child.ws
    have hlens : (projectedBank raw lanes).length = lanes.length := by simp [projectedBank]
    rw [hlens]
    have ps := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp hSizes).1
    have cs := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp hSizes).2
    rw [lenW_eq] at ps cs
    have subtract := laneVal_sub_packed lanes.length child.pz (packFlags test lanes.length 0)
      after.1 (packFlags_small _ _ _) (fun i hi => by
        rw [laneVal_flags test _ _ i hi]
        have bound := h32 i hi
        split <;> omega)
    refine ⟨subtract.1, fun i hi => ?_⟩
    rw [subtract.2 i hi, laneVal_flags test _ _ i hi, Nat.zero_add]
    by_cases applies : test i = true
    · rw [ite_eq_left applies]
      obtain ⟨_, used, av, reached, available, cost⟩ := previous.2 i hi
      let cut := (lanes.getD i (0,0)).1
      simp only [test, projectedBank_get raw lanes hi, land_eq, Bool.and_eq_true, Nat.beq_eq] at applies
      obtain ⟨eq, free⟩ := applies
      have available' : ∀ w ∈ child.ws, inAvailM cut (av ∪ avMOf raw cut) (w.tt &&& cut) := by
        intro w member
        rcases sources w member with output | older
        · rw [output]
          change freeResult raw cut child.ls = true at free
          rcases freeResult_available free with zero | one | input
          · exact Or.inl zero
          · exact Or.inr (Or.inl one)
          · exact Or.inr (Or.inr (Finset.mem_union_right _ input))
        · obtain ⟨v, hv, same⟩ := List.mem_map.mp older
          rw [← same]
          rcases available v hv with zero | one | input
          · exact Or.inl zero
          · exact Or.inr (Or.inl one)
          · exact Or.inr (Or.inr (Finset.mem_union_left _ input))
      rw [((sumC_props old ps).2 i hi).1, ((sumC_props new cs).2 i hi).1] at eq
      have hi32 := h32 i hi
      have hi62 := (after.2 i hi).1
      refine ⟨by omega, used, av ∪ avMOf raw cut, reachAv_with_inputs reached, available', ?_⟩
      omega
    · simpa [Bool.eq_false_iff.mpr applies] using after.2 i hi
  · change LaneInvOne inverter (avMOf raw) lanes k (child.pz - 0) child.ws
    simpa only [Nat.sub_zero] using after

end PEqualNP.Lease125030FastLower

