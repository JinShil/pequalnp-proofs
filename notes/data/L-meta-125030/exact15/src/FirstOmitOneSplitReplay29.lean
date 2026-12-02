import FirstOmitOneSplitData
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_29_0 : List GatePacket := [(false, 0x104107df, 0x860820822861860, 0x8765423), (false, 0x104107df, 0x860820822861860, 0x87654231)]
def childPack_29_2 : List GatePacket := [(false, 0x107d041f, 0x860820822861860, 0x8765321), (false, 0x107d041f, 0x860820822861860, 0x8765324)]
def childPack_29_4 : List GatePacket := [(false, 0x107d041f, 0x860820822861860, 0x87653241), (false, 0x1f41041f, 0x860820822861860, 0x8764325)]
def childPack_29_6 : List GatePacket := [(false, 0x1f41041f, 0x860820822861860, 0x87643251), (false, 0x1451451f, 0x860820822861860, 0x765432)]
def childPack_29_8 : List GatePacket := [(false, 0x1451451f, 0x860820822861860, 0x7654321), (false, 0x104107d0, 0x860820822861860, 0x8765413)]
def childPack_29_10 : List GatePacket := [(false, 0x107d0410, 0x860820822861860, 0x876531), (false, 0x107d0410, 0x860820822861860, 0x8765314)]
def childPack_29_12 : List GatePacket := [(false, 0x1f410410, 0x860820822861860, 0x8764315), (false, 0x14514514, 0x860820822861860, 0x765431)]
def childPack_29_14 : List GatePacket := [(false, 0x1f0007c0, 0x860820822861860, 0x8764213), (false, 0x1f0007c0, 0x860820822861860, 0x8764215)]
def childPack_29_16 : List GatePacket := [(false, 0x1f0007c0, 0x860820822861860, 0x87642153), (false, 0x1f7c0000, 0x860820822861860, 0x8763214)]
def childPack_29_18 : List GatePacket := [(false, 0x1f7c0000, 0x860820822861860, 0x8763215), (false, 0x1f7c0000, 0x860820822861860, 0x87632154)]
def childPack_29_20 : List GatePacket := [(false, 0x1f041041, 0x860820822861860, 0x874321), (false, 0x1f041041, 0x860820822861860, 0x8743215)]
def childPack_29_22 : List GatePacket := [(true, 0xf3cf3c0, 0x860820822861860, 0x8765432), (true, 0xf3cf3c0, 0x860820822861860, 0x87654321)]
def childPack_29_24 : List GatePacket := [(true, 0x1f7df01f, 0x860820822861860, 0x8765421), (true, 0x1f7df01f, 0x860820822861860, 0x87654213)]
def childPack_29_26 : List GatePacket := [(true, 0x1f01f7df, 0x860820822861860, 0x8765321), (true, 0x1f01f7df, 0x860820822861860, 0x87653214)]

def restore_29 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_29.2.ws cell target lanes ticket

def childGroups_29 : List (List GatePacket) := [childPack_29_0, childPack_29_2, childPack_29_4, childPack_29_6, childPack_29_8, childPack_29_10, childPack_29_12, childPack_29_14, childPack_29_16, childPack_29_18, childPack_29_20, childPack_29_22, childPack_29_24, childPack_29_26]

def childReject_29 (ticket : GatePacket) : Bool :=
  let s := restore_29 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_29 : childGroups_29.flatten.map restore_29 = restart_29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_29_0 : childPack_29_0.all childReject_29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_29_2 : childPack_29_2.all childReject_29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_29_4 : childPack_29_4.all childReject_29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_29_6 : childPack_29_6.all childReject_29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_29_8 : childPack_29_8.all childReject_29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_29_10 : childPack_29_10.all childReject_29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_29_12 : childPack_29_12.all childReject_29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_29_14 : childPack_29_14.all childReject_29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_29_16 : childPack_29_16.all childReject_29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_29_18 : childPack_29_18.all childReject_29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_29_20 : childPack_29_20.all childReject_29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_29_22 : childPack_29_22.all childReject_29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_29_24 : childPack_29_24.all childReject_29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_29_26 : childPack_29_26.all childReject_29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_29 : restart_29.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 c.1 c.2) = true := by
  rw [← child_frontier_29]
  have checks : childGroups_29.all (fun g => g.all childReject_29) = true := by
    simp only [childGroups_29, List.all_cons, List.all_nil, verified_childPack_29_0, verified_childPack_29_2, verified_childPack_29_4, verified_childPack_29_6, verified_childPack_29_8, verified_childPack_29_10, verified_childPack_29_12, verified_childPack_29_14, verified_childPack_29_16, verified_childPack_29_18, verified_childPack_29_20, verified_childPack_29_22, verified_childPack_29_24, verified_childPack_29_26, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_29 : isGoalW target stalledParent_29.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_29 : batchCompute 11 (packetGroup_5.getD 4 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8 stalledParent_29
    missedGoal_29 children_done_29

end PEqualNP.Lease125030FastLower.FirstOmitOne
