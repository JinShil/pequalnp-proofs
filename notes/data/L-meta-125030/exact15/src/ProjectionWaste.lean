import OneLane
import TightCompleteness

namespace PEqualNP.Lease125030FastLower

theorem reachAv_with_inputs {α : Type} [DecidableEq α]
    {bop : α → α → Finset α} {uop : α → Finset α} {n : Nat} {initial found : Finset α}
    (h : reachAv bop uop n initial found) :
    reachAv bop uop n initial (found ∪ initial) := by
  induction n generalizing initial with
  | zero => exact Finset.union_subset h (Finset.Subset.refl _)
  | succ n ih =>
    rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,next⟩ | ⟨a,ha,z,hz,next⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz, reachAv_subset_right (ih next)
        (Finset.union_subset_union (Finset.Subset.refl _) (Finset.subset_insert _ _))⟩)
    · exact Or.inr (Or.inr ⟨a,ha,z,hz, reachAv_subset_right (ih next)
        (Finset.union_subset_union (Finset.Subset.refl _) (Finset.subset_insert _ _))⟩)

def paidBalance (s : St) (idx : Nat) : Nat := laneVal s.pz idx + laneVal (sumC s.ws) idx

def freeResult (raw : List Nat) (mask z : Nat) : Bool :=
  let piece := z &&& mask
  Nat.beq piece 0 || Nat.beq piece mask || (listedInputs raw mask).contains piece

def noWastedCharge (raw : List Nat) (lanes : List (Nat × Nat)) (parent child : St) : Bool :=
  if Nat.ble parent.ws.length 63 && Nat.ble child.ws.length 63 then
    (List.range lanes.length).all (fun i =>
      !(Nat.beq (laneVal child.pz i) 32 &&
        Nat.beq (paidBalance parent i) (paidBalance child i) &&
        freeResult raw (lanes.getD i (0,0)).1 child.ls))
  else true

theorem freeResult_available {raw : List Nat} {mask z : Nat} (reuse : freeResult raw mask z = true) :
    inAvailM mask (avMOf raw mask) (z &&& mask) := by
  unfold freeResult at reuse
  simp only [Bool.or_eq_true, Nat.beq_eq] at reuse
  rcases reuse with (zero | one) | listed
  · exact Or.inl zero
  · exact Or.inr (Or.inl one)
  · exact Or.inr (Or.inr (listedInputs_member (List.contains_iff_mem.mp listed)))

theorem noWastedCharge_sound {raw : List Nat} {M target inverter k : Nat}
    {pairs lanes : List (Nat × Nat)} {parent child : St} {tail : List Nat}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (onlyInversion p.1 (inverter &&& p.1)) (target &&& p.1)
        (p.2 - 1) (avMOf raw p.1))
    (old : ∀ w ∈ parent.ws, WWF M pairs lanes w)
    (new : ∀ w ∈ child.ws, WWF M pairs lanes w)
    (diff : (child.ws.map W.tt).Nodup)
    (previous : LaneInvOne inverter (avMOf raw) lanes (k+1) parent.pz parent.ws)
    (sources : ∀ w ∈ child.ws, w.tt = child.ls ∨ w.tt ∈ parent.ws.map W.tt)
    (fits : tail.length ≤ k)
    (valid : liveTrace (bopM M) (onlyInversion M inverter) target tail (child.ws.map W.tt).toFinset) :
    noWastedCharge raw lanes parent child = true := by
  unfold noWastedCharge
  split
  · rename_i lengths
    have parentSize := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp lengths).1
    have childSize := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp lengths).2
    apply List.all_eq_true.mpr
    intro i member
    have hi := List.mem_range.mp member
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro waste
    simp only [Bool.and_eq_true, Nat.beq_eq] at waste
    obtain ⟨⟨tight, equal⟩, free⟩ := waste
    let cut := lanes.getD i (0,0)
    have chosen : cut ∈ lanes := by
      rw [show cut = lanes.getD i (0,0) from rfl, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi]
      exact List.getElem_mem hi
    obtain ⟨maskSub, pos, neg, positiveBound, noSmall⟩ := hL_ok cut chosen
    obtain ⟨_, u, av, hr, hw, cost⟩ := previous.2 i hi
    have hcut : ∀ t ∈ (child.ws.map W.tt).toFinset,
        inAvailM cut.1 (av ∪ avMOf raw cut.1) (t &&& cut.1) := by
      intro t ht
      obtain ⟨w, hwc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
      rcases sources w hwc with newOutput | existing
      · rw [newOutput]
        rcases freeResult_available free with zero | one | available
        · exact Or.inl zero
        · exact Or.inr (Or.inl one)
        · exact Or.inr (Or.inr (Finset.mem_union_right _ available))
      · obtain ⟨v,hv,eq⟩ := List.mem_map.mp existing
        rw [← eq]
        rcases hw v hv with zero | one | okay
        · exact Or.inl zero
        · exact Or.inr (Or.inl one)
        · exact Or.inr (Or.inr (Finset.mem_union_left _ okay))
    obtain ⟨gates, fewer, project⟩ := liveTrace_proj_submat_one maskSub pos neg tail _
      (av ∪ avMOf raw cut.1) valid hcut
    have candidate := reachAv_build (reachAv_with_inputs hr) project
    have currentFlat : sumLaneC child.ws i ≤
        ((child.ws.map W.tt).toFinset.filter (fun t => isFlatOn cut.1 t = true)).card :=
      sumLaneC_le_filter diff new hi
    unfold paidBalance at equal
    rw [tight, ((sumC_props old parentSize).2 i hi).1, ((sumC_props new childSize).2 i hi).1] at equal
    change laneVal parent.pz i + cut.2 + sumLaneC parent.ws i = 32 + u + (k+1) at cost
    have trim : u + gates ≤ cut.2 - 1 := by omega
    exact noSmall (build_mono candidate trim)
  · rfl


end PEqualNP.Lease125030FastLower
