import FirstOmitOneSplitData
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_24_0 : List GatePacket := [(false, 0x1f0007df, 0x860820862861860, 0x9876532), (false, 0x1f0007df, 0x860820862861860, 0x98765321)]
def childPack_24_2 : List GatePacket := [(false, 0x1f0007df, 0x860820862861860, 0x98765324), (false, 0x1f7c001f, 0x860820862861860, 0x9876432)]
def childPack_24_4 : List GatePacket := [(false, 0x1f7c001f, 0x860820862861860, 0x98764321), (false, 0x1f7c001f, 0x860820862861860, 0x98764325)]
def childPack_24_6 : List GatePacket := [(false, 0x1f41041f, 0x860820822861860, 0x87654329), (false, 0x1f0007c0, 0x860820862861860, 0x9876521)]
def childPack_24_8 : List GatePacket := [(false, 0x1f0007c0, 0x860820862861860, 0x98765213), (false, 0x1f0007c0, 0x860820862861860, 0x98765214)]
def childPack_24_10 : List GatePacket := [(false, 0x1f7c0000, 0x860820862861860, 0x9876421), (false, 0x1f7c0000, 0x860820862861860, 0x98764213)]
def childPack_24_12 : List GatePacket := [(false, 0x1f7c0000, 0x860820862861860, 0x98764215), (false, 0x1f041041, 0x860820862861860, 0x9875421)]
def childPack_24_14 : List GatePacket := [(false, 0x1f041041, 0x860820862861860, 0x98754213), (false, 0x1f410410, 0x860820822861860, 0x87654219)]
def childPack_24_16 : List GatePacket := [(true, 0x7df7c0, 0x860820862861860, 0x98765432), (true, 0x1f7df7c0, 0x860820862861860, 0x98765431)]
def childPack_24_18 : List GatePacket := [(true, 0x1f7df01f, 0x860820862861860, 0x98765321), (true, 0x1f01f7df, 0x860820862861860, 0x98764321)]

def restore_24 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_24.2.ws cell target lanes ticket

def childGroups_24 : List (List GatePacket) := [childPack_24_0, childPack_24_2, childPack_24_4, childPack_24_6, childPack_24_8, childPack_24_10, childPack_24_12, childPack_24_14, childPack_24_16, childPack_24_18]

def childReject_24 (ticket : GatePacket) : Bool :=
  let s := restore_24 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_24 : childGroups_24.flatten.map restore_24 = restart_24 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_24_0 : childPack_24_0.all childReject_24 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_24_2 : childPack_24_2.all childReject_24 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_24_4 : childPack_24_4.all childReject_24 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_24_6 : childPack_24_6.all childReject_24 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_24_8 : childPack_24_8.all childReject_24 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_24_10 : childPack_24_10.all childReject_24 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_24_12 : childPack_24_12.all childReject_24 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_24_14 : childPack_24_14.all childReject_24 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_24_16 : childPack_24_16.all childReject_24 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_24_18 : childPack_24_18.all childReject_24 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_24 : restart_24.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 c.1 c.2) = true := by
  rw [← child_frontier_24]
  have checks : childGroups_24.all (fun g => g.all childReject_24) = true := by
    simp only [childGroups_24, List.all_cons, List.all_nil, verified_childPack_24_0, verified_childPack_24_2, verified_childPack_24_4, verified_childPack_24_6, verified_childPack_24_8, verified_childPack_24_10, verified_childPack_24_12, verified_childPack_24_14, verified_childPack_24_16, verified_childPack_24_18, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_24 : isGoalW target stalledParent_24.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_24 : batchCompute 11 (packetGroup_4.getD 4 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8 stalledParent_24
    missedGoal_24 children_done_24

end PEqualNP.Lease125030FastLower.FirstOmitOne
