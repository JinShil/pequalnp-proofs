import FirstOmitOneSplitData
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower


def restore_19 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_19.2.ws cell target lanes ticket

def childGroups_19 : List (List GatePacket) := []

def childReject_19 (ticket : GatePacket) : Bool :=
  let s := restore_19 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_19 : childGroups_19.flatten.map restore_19 = restart_19 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_19 : restart_19.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 c.1 c.2) = true := by
  rw [← child_frontier_19]
  have checks : childGroups_19.all (fun g => g.all childReject_19) = true := by
    simp only [childGroups_19, List.all_cons, List.all_nil]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_19 : isGoalW target stalledParent_19.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_19 : batchCompute 11 (packetGroup_3.getD 4 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8 stalledParent_19
    missedGoal_19 children_done_19

end PEqualNP.Lease125030FastLower.FirstOmitOne
