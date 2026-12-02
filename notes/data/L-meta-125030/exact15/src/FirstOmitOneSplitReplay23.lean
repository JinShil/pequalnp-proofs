import FirstOmitOneSplitData
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_23_0 : List GatePacket := [(false, 0x1f0007df, 0x860820862861860, 0x8765421), (false, 0x1f0007df, 0x860820862861860, 0x8765423)]
def childPack_23_2 : List GatePacket := [(false, 0x1f0007df, 0x860820862861860, 0x87654231), (false, 0x1f7c001f, 0x860820862861860, 0x8765321)]
def childPack_23_4 : List GatePacket := [(false, 0x1f7c001f, 0x860820862861860, 0x8765324), (false, 0x1f7c001f, 0x860820862861860, 0x87653241)]
def childPack_23_6 : List GatePacket := [(false, 0x1f41041f, 0x860820822861860, 0x7654328), (false, 0x1f41041f, 0x860820822861860, 0x76543281)]
def childPack_23_8 : List GatePacket := [(false, 0x1f0007c0, 0x860820862861860, 0x876541), (false, 0x1f0007c0, 0x860820862861860, 0x8765412)]
def childPack_23_10 : List GatePacket := [(false, 0x1f0007c0, 0x860820862861860, 0x8765413), (false, 0x1f0007c0, 0x860820862861860, 0x87654132)]
def childPack_23_12 : List GatePacket := [(false, 0x1f7c0000, 0x860820862861860, 0x876531), (false, 0x1f7c0000, 0x860820862861860, 0x8765312)]
def childPack_23_14 : List GatePacket := [(false, 0x1f7c0000, 0x860820862861860, 0x8765314), (false, 0x1f7c0000, 0x860820862861860, 0x87653142)]
def childPack_23_16 : List GatePacket := [(false, 0x1f041041, 0x860820862861860, 0x8764312), (false, 0x1f410410, 0x860820822861860, 0x76543182)]
def childPack_23_18 : List GatePacket := [(true, 0x7df7c0, 0x860820862861860, 0x8765432), (true, 0x7df7c0, 0x860820862861860, 0x87654321)]
def childPack_23_20 : List GatePacket := [(true, 0x1f7df01f, 0x860820862861860, 0x8765421), (true, 0x1f7df01f, 0x860820862861860, 0x87654213)]
def childPack_23_22 : List GatePacket := [(true, 0x1f01f7df, 0x860820862861860, 0x8765321), (true, 0x1f01f7df, 0x860820862861860, 0x87653214)]

def restore_23 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_23.2.ws cell target lanes ticket

def childGroups_23 : List (List GatePacket) := [childPack_23_0, childPack_23_2, childPack_23_4, childPack_23_6, childPack_23_8, childPack_23_10, childPack_23_12, childPack_23_14, childPack_23_16, childPack_23_18, childPack_23_20, childPack_23_22]

def childReject_23 (ticket : GatePacket) : Bool :=
  let s := restore_23 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_23 : childGroups_23.flatten.map restore_23 = restart_23 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_23_0 : childPack_23_0.all childReject_23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_23_2 : childPack_23_2.all childReject_23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_23_4 : childPack_23_4.all childReject_23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_23_6 : childPack_23_6.all childReject_23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_23_8 : childPack_23_8.all childReject_23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_23_10 : childPack_23_10.all childReject_23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_23_12 : childPack_23_12.all childReject_23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_23_14 : childPack_23_14.all childReject_23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_23_16 : childPack_23_16.all childReject_23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_23_18 : childPack_23_18.all childReject_23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_23_20 : childPack_23_20.all childReject_23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_23_22 : childPack_23_22.all childReject_23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_23 : restart_23.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 c.1 c.2) = true := by
  rw [← child_frontier_23]
  have checks : childGroups_23.all (fun g => g.all childReject_23) = true := by
    simp only [childGroups_23, List.all_cons, List.all_nil, verified_childPack_23_0, verified_childPack_23_2, verified_childPack_23_4, verified_childPack_23_6, verified_childPack_23_8, verified_childPack_23_10, verified_childPack_23_12, verified_childPack_23_14, verified_childPack_23_16, verified_childPack_23_18, verified_childPack_23_20, verified_childPack_23_22, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_23 : isGoalW target stalledParent_23.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_23 : batchCompute 11 (packetGroup_4.getD 3 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8 stalledParent_23
    missedGoal_23 children_done_23

end PEqualNP.Lease125030FastLower.FirstOmitOne
