import FirstOmitOneSplitData
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_28_0 : List GatePacket := [(false, 0x104107df, 0x860820862861860, 0x8765423), (false, 0x104107df, 0x860820862861860, 0x87654231)]
def childPack_28_2 : List GatePacket := [(false, 0x107d041f, 0x860820862861860, 0x8765321), (false, 0x107d041f, 0x860820862861860, 0x87653241)]
def childPack_28_4 : List GatePacket := [(false, 0x1f41041f, 0x860820862861860, 0x87643251), (false, 0x1451451f, 0x860820862861860, 0x7654321)]
def childPack_28_6 : List GatePacket := [(false, 0x1f00001f, 0x860820862861860, 0x8764312), (false, 0x1f00001f, 0x860820862861860, 0x8764315)]
def childPack_28_8 : List GatePacket := [(false, 0x1f00001f, 0x860820862861860, 0x87643152), (false, 0x1f0007c0, 0x860820862861860, 0x8764213)]
def childPack_28_10 : List GatePacket := [(false, 0x1f0007c0, 0x860820862861860, 0x8764215), (false, 0x1f0007c0, 0x860820862861860, 0x87642153)]
def childPack_28_12 : List GatePacket := [(false, 0x1f7c0000, 0x860820862861860, 0x8763214), (false, 0x1f7c0000, 0x860820862861860, 0x8763215)]
def childPack_28_14 : List GatePacket := [(false, 0x1f7c0000, 0x860820862861860, 0x87632154), (false, 0x1f041041, 0x860820862861860, 0x874321)]
def childPack_28_16 : List GatePacket := [(false, 0x1f041041, 0x860820862861860, 0x8743215), (true, 0xf3cf3c0, 0x860820862861860, 0x8765432)]
def childPack_28_18 : List GatePacket := [(true, 0xf3cf3c0, 0x860820862861860, 0x87654321), (true, 0x1f7df7c0, 0x860820862861860, 0x8765431)]
def childPack_28_20 : List GatePacket := [(true, 0x1f7df7c0, 0x860820862861860, 0x87654312), (true, 0x1f7df01f, 0x860820862861860, 0x8765421)]
def childPack_28_22 : List GatePacket := [(true, 0x1f7df01f, 0x860820862861860, 0x87654213), (true, 0x1f01f7df, 0x860820862861860, 0x8765321)]
def childPack_28_24 : List GatePacket := [(true, 0x1f01f7df, 0x860820862861860, 0x87653214)]

def restore_28 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_28.2.ws cell target lanes ticket

def childGroups_28 : List (List GatePacket) := [childPack_28_0, childPack_28_2, childPack_28_4, childPack_28_6, childPack_28_8, childPack_28_10, childPack_28_12, childPack_28_14, childPack_28_16, childPack_28_18, childPack_28_20, childPack_28_22, childPack_28_24]

def childReject_28 (ticket : GatePacket) : Bool :=
  let s := restore_28 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_28 : childGroups_28.flatten.map restore_28 = restart_28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_28_0 : childPack_28_0.all childReject_28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_28_2 : childPack_28_2.all childReject_28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_28_4 : childPack_28_4.all childReject_28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_28_6 : childPack_28_6.all childReject_28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_28_8 : childPack_28_8.all childReject_28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_28_10 : childPack_28_10.all childReject_28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_28_12 : childPack_28_12.all childReject_28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_28_14 : childPack_28_14.all childReject_28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_28_16 : childPack_28_16.all childReject_28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_28_18 : childPack_28_18.all childReject_28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_28_20 : childPack_28_20.all childReject_28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_28_22 : childPack_28_22.all childReject_28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_28_24 : childPack_28_24.all childReject_28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_28 : restart_28.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 c.1 c.2) = true := by
  rw [← child_frontier_28]
  have checks : childGroups_28.all (fun g => g.all childReject_28) = true := by
    simp only [childGroups_28, List.all_cons, List.all_nil, verified_childPack_28_0, verified_childPack_28_2, verified_childPack_28_4, verified_childPack_28_6, verified_childPack_28_8, verified_childPack_28_10, verified_childPack_28_12, verified_childPack_28_14, verified_childPack_28_16, verified_childPack_28_18, verified_childPack_28_20, verified_childPack_28_22, verified_childPack_28_24, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_28 : isGoalW target stalledParent_28.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_28 : batchCompute 11 (packetGroup_5.getD 3 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8 stalledParent_28
    missedGoal_28 children_done_28

end PEqualNP.Lease125030FastLower.FirstOmitOne
