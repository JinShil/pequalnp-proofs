import FirstOmitOneSplitData
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower


def restore_16 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_16.2.ws cell target lanes ticket

def childGroups_16 : List (List GatePacket) := []

def childReject_16 (ticket : GatePacket) : Bool :=
  let s := restore_16 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_16 : childGroups_16.flatten.map restore_16 = restart_16 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_16 : restart_16.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 c.1 c.2) = true := by
  rw [← child_frontier_16]
  have checks : childGroups_16.all (fun g => g.all childReject_16) = true := by
    simp only [childGroups_16, List.all_cons, List.all_nil]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_16 : isGoalW target stalledParent_16.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_16 : batchCompute 11 (packetGroup_3.getD 1 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8 stalledParent_16
    missedGoal_16 children_done_16

end PEqualNP.Lease125030FastLower.FirstOmitOne
