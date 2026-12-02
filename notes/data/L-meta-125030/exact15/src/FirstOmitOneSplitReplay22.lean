import FirstOmitOneSplitData
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_22_0 : List GatePacket := [(false, 0x1f0007df, 0x860820862861860, 0x8765421), (false, 0x1f0007df, 0x860820862861860, 0x8765423)]
def childPack_22_2 : List GatePacket := [(false, 0x1f0007df, 0x860820862861860, 0x87654231), (false, 0x1f7c001f, 0x860820862861860, 0x8765321)]
def childPack_22_4 : List GatePacket := [(false, 0x1f7c001f, 0x860820862861860, 0x8765324), (false, 0x1f7c001f, 0x860820862861860, 0x87653241)]
def childPack_22_6 : List GatePacket := [(false, 0x1f41041f, 0x860820822861860, 0x76543281), (true, 0x7df7c0, 0x860820862861860, 0x8765432)]
def childPack_22_8 : List GatePacket := [(true, 0x7df7c0, 0x860820862861860, 0x87654321), (true, 0x1f7df7c0, 0x860820862861860, 0x8765431)]
def childPack_22_10 : List GatePacket := [(true, 0x1f7df7c0, 0x860820862861860, 0x87654312), (true, 0x1f7df01f, 0x860820862861860, 0x8765421)]
def childPack_22_12 : List GatePacket := [(true, 0x1f7df01f, 0x860820862861860, 0x87654213), (true, 0x1f01f7df, 0x860820862861860, 0x8765321)]
def childPack_22_14 : List GatePacket := [(true, 0x1f01f7df, 0x860820862861860, 0x87653214)]

def restore_22 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_22.2.ws cell target lanes ticket

def childGroups_22 : List (List GatePacket) := [childPack_22_0, childPack_22_2, childPack_22_4, childPack_22_6, childPack_22_8, childPack_22_10, childPack_22_12, childPack_22_14]

def childReject_22 (ticket : GatePacket) : Bool :=
  let s := restore_22 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_22 : childGroups_22.flatten.map restore_22 = restart_22 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_22_0 : childPack_22_0.all childReject_22 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_22_2 : childPack_22_2.all childReject_22 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_22_4 : childPack_22_4.all childReject_22 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_22_6 : childPack_22_6.all childReject_22 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_22_8 : childPack_22_8.all childReject_22 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_22_10 : childPack_22_10.all childReject_22 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_22_12 : childPack_22_12.all childReject_22 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_22_14 : childPack_22_14.all childReject_22 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_22 : restart_22.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 c.1 c.2) = true := by
  rw [← child_frontier_22]
  have checks : childGroups_22.all (fun g => g.all childReject_22) = true := by
    simp only [childGroups_22, List.all_cons, List.all_nil, verified_childPack_22_0, verified_childPack_22_2, verified_childPack_22_4, verified_childPack_22_6, verified_childPack_22_8, verified_childPack_22_10, verified_childPack_22_12, verified_childPack_22_14, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_22 : isGoalW target stalledParent_22.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_22 : batchCompute 11 (packetGroup_4.getD 2 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8 stalledParent_22
    missedGoal_22 children_done_22

end PEqualNP.Lease125030FastLower.FirstOmitOne
