import TightSearch

namespace PEqualNP.Lease125030FastLower

lemma laneVal_packFlatA (tt : Nat) (lanes : List (Nat × Nat)) (l : Nat)
    (hl : l < lanes.length) :
    laneVal (packFlatA tt lanes) l =
      if Nat.land tt (lanes.getD l (0,0)).1 = 0 then 1 else 0 := by
  induction lanes generalizing l with
  | nil => simp at hl
  | cons lane tail ih =>
    cases l with
    | zero =>
      rw [laneVal_zero]
      simp only [packFlatA, List.getD_cons_zero, land_eq]
      by_cases h : tt &&& lane.1 = 0 <;> simp [Nat.beq_eq, h]
    | succ l =>
      rw [laneVal_succ]
      have h : ((if Nat.beq (Nat.land tt lane.1) 0 then 1 else 0) +
          64 * packFlatA tt tail) / 64 = packFlatA tt tail := by
        split_ifs <;> omega
      simp only [packFlatA, List.getD_cons_succ]
      rw [h]
      exact ih l (by simpa using hl)

lemma laneVal_packFlatB (tt : Nat) (lanes : List (Nat × Nat)) (l : Nat)
    (hl : l < lanes.length) :
    laneVal (packFlatB tt lanes) l =
      if Nat.land tt (lanes.getD l (0,0)).1 = (lanes.getD l (0,0)).1 then 1 else 0 := by
  induction lanes generalizing l with
  | nil => simp at hl
  | cons lane tail ih =>
    cases l with
    | zero =>
      rw [laneVal_zero]
      simp only [packFlatB, List.getD_cons_zero, land_eq]
      by_cases h : tt &&& lane.1 = lane.1 <;> simp [Nat.beq_eq, h]
    | succ l =>
      rw [laneVal_succ]
      have h : ((if Nat.beq (Nat.land tt lane.1) lane.1 then 1 else 0) +
          64 * packFlatB tt tail) / 64 = packFlatB tt tail := by
        split_ifs <;> omega
      simp only [packFlatB, List.getD_cons_succ]
      rw [h]
      exact ih l (by simpa using hl)

lemma exactWire_valid {M : Nat} {pairs lanes : List (Nat × Nat)} {w : W}
    (valid : WWF M pairs lanes w) : WWF M pairs lanes (exactWire lanes w) :=
  ⟨valid.sub, valid.hlo, valid.hhi, valid.hs1, valid.hs0,
    packFlatA_bitLane w.tt lanes, packFlatB_bitLane w.tt lanes, rfl⟩

lemma exactWire_c_lane (lanes : List (Nat × Nat)) (w : W) (l : Nat)
    (hl : l < lanes.length) :
    laneVal (exactWire lanes w).c l =
      if isFlatOn (lanes.getD l (0,0)).1 w.tt then 1 else 0 := by
  rw [show (exactWire lanes w).c = packFlatA w.tt lanes ||| packFlatB w.tt lanes from rfl]
  rw [laneVal_lor, laneVal_packFlatA w.tt lanes l hl, laneVal_packFlatB w.tt lanes l hl]
  simp only [land_eq, isFlatOn_iff]
  have combine (a b : Prop) [Decidable a] [Decidable b] :
      ((if a then 1 else 0 : Nat) ||| (if b then 1 else 0)) = (if a ∨ b then 1 else 0) := by
    by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]
  exact combine _ _

lemma exactWire_c_mono {M : Nat} {pairs lanes : List (Nat × Nat)} {w : W}
    (valid : WWF M pairs lanes w) (l : Nat) (hl : l < lanes.length) :
    laneVal w.c l ≤ laneVal (exactWire lanes w).c l := by
  have old := (WWF_c_bitLane valid).2 l hl
  rw [exactWire_c_lane lanes w l hl]
  by_cases flat : isFlatOn (lanes.getD l (0,0)).1 w.tt = true
  · rw [ite_eq_left flat]; exact old.1
  · have h0 : laneVal w.c l = 0 := by
      by_contra h
      exact flat (old.2 (by have := old.1; omega))
    rw [ite_eq_right flat, h0]

lemma tightened_valid {M : Nat} {pairs lanes : List (Nat × Nat)} {s : St}
    (valid : ∀ w ∈ s.ws, WWF M pairs lanes w) :
    ∀ w ∈ (tightenHead lanes s).ws, WWF M pairs lanes w := by
  intro w mem
  obtain ⟨rank, allowance, wires⟩ := s
  cases wires with
  | nil => exact valid w mem
  | cons head tail =>
    have hm : w ∈ exactWire lanes head :: tail := mem
    rcases List.mem_cons.mp hm with rfl | other
    · exact exactWire_valid (valid _ (by simp))
    · exact valid w (List.mem_cons_of_mem _ other)

lemma tightened_same (lanes : List (Nat × Nat)) (s : St) :
    (tightenHead lanes s).ws.map W.tt = s.ws.map W.tt := by
  rcases s with ⟨rank, allowance, wires⟩
  cases wires <;> rfl

lemma tightened_laneInv {M budget : Nat} {avM_fn : Nat → Finset Nat}
    {pairs lanes : List (Nat × Nat)} {s : St}
    (valid : ∀ w ∈ s.ws, WWF M pairs lanes w)
    (inv : LaneInv avM_fn lanes budget s.pz s.ws)
    (nonempty : ∀ l < lanes.length, 32 ≤ laneVal s.pz l) :
    LaneInv avM_fn lanes budget (tightenHead lanes s).pz (tightenHead lanes s).ws := by
  obtain ⟨rank, pz, wires⟩ := s
  cases wires with
  | nil => exact inv
  | cons w rest =>
    change (∀ l < lanes.length, 32 ≤ laneVal pz l) at nonempty
    let fresh := exactWire lanes w
    have hw := valid w (by simp)
    have before := WWF_c_bitLane hw
    have after := WWF_c_bitLane (exactWire_valid hw)
    have d := laneVal_sub_packed lanes.length fresh.c w.c after.1 before.1
      (fun l hl => exactWire_c_mono hw l hl)
    have dOne (l : Nat) (hl : l < lanes.length) : laneVal (fresh.c - w.c) l ≤ 1 := by
      rw [d.2 l hl]
      have h1 : laneVal fresh.c l ≤ 1 := (after.2 l hl).1
      omega
    have sub := laneVal_sub_packed lanes.length pz (fresh.c - w.c) inv.1 d.1
      (fun l hl => by have := dOne l hl; have := nonempty l hl; omega)
    refine ⟨sub.1, fun l hl => ?_⟩
    obtain ⟨ok, u, av, reach, available, hcost⟩ := inv.2 l hl
    change laneVal pz l ≤ 62 at ok
    change laneVal pz l + _ + sumLaneC (w :: rest) l = _ at hcost
    refine ⟨?_, u, av, reach, ?_, ?_⟩
    · change laneVal (pz - (fresh.c - w.c)) l ≤ 62
      rw [sub.2 l hl]
      omega
    · intro v hv
      have mem : v ∈ fresh :: rest := hv
      rcases List.mem_cons.mp mem with rfl | hm
      · exact available w (by simp)
      · exact available v (List.mem_cons_of_mem _ hm)
    · change laneVal (pz - (fresh.c - w.c)) l + _ + sumLaneC (fresh :: rest) l = _
      rw [sub.2 l hl, d.2 l hl]
      simp only [sumLaneC, List.map_cons, List.sum_cons] at hcost ⊢
      have hd : laneVal w.c l ≤ laneVal fresh.c l := exactWire_c_mono hw l hl
      have h1 : laneVal fresh.c l ≤ 1 := (after.2 l hl).1
      have h32 := nonempty l hl
      omega

end PEqualNP.Lease125030FastLower
