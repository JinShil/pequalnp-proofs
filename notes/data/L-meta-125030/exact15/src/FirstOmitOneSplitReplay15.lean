import FirstOmitOneSplitData
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower


def restore_15 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_15.2.ws cell target lanes ticket

def childGroups_15 : List (List GatePacket) := []

def childReject_15 (ticket : GatePacket) : Bool :=
  let s := restore_15 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_15 : childGroups_15.flatten.map restore_15 = restart_15 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_15 : restart_15.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 c.1 c.2) = true := by
  rw [← child_frontier_15]
  have checks : childGroups_15.all (fun g => g.all childReject_15) = true := by
    simp only [childGroups_15, List.all_cons, List.all_nil]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_15 : isGoalW target stalledParent_15.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_15 : batchCompute 11 (packetGroup_3.getD 0 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8 stalledParent_15
    missedGoal_15 children_done_15

end PEqualNP.Lease125030FastLower.FirstOmitOne
