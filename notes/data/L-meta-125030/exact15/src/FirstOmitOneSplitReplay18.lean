import FirstOmitOneSplitData
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_18_0 : List GatePacket := [(false, 0x7c07df, 0x860820862861860, 0x9876532), (false, 0x7c07df, 0x860820862861860, 0x98765321)]
def childPack_18_2 : List GatePacket := [(false, 0x7c07df, 0x860820862861860, 0x98765324), (false, 0x1f0007df, 0x860820862861860, 0x9876432)]
def childPack_18_4 : List GatePacket := [(false, 0x1f0007df, 0x860820862861860, 0x98764321), (false, 0x1f0007df, 0x860820862861860, 0x98764325)]
def childPack_18_6 : List GatePacket := [(false, 0x104107df, 0x860820862861860, 0x8765432), (false, 0x104107df, 0x860820862861860, 0x87654321)]
def childPack_18_8 : List GatePacket := [(false, 0x104107df, 0x860820822861860, 0x87654329), (false, 0x7c001f, 0x860820862861860, 0x9876531)]
def childPack_18_10 : List GatePacket := [(false, 0x7c001f, 0x860820862861860, 0x98765312), (false, 0x7c001f, 0x860820862861860, 0x98765314)]
def childPack_18_12 : List GatePacket := [(false, 0x1f00001f, 0x860820862861860, 0x9876431), (false, 0x1f00001f, 0x860820862861860, 0x98764312)]
def childPack_18_14 : List GatePacket := [(false, 0x1f00001f, 0x860820862861860, 0x98764315), (false, 0x410411f, 0x860820862861860, 0x9765431)]
def childPack_18_16 : List GatePacket := [(false, 0x410411f, 0x860820862861860, 0x97654312), (false, 0x1041041f, 0x860820862861860, 0x8765431)]
def childPack_18_18 : List GatePacket := [(false, 0x1041041f, 0x860820862861860, 0x87654312), (false, 0x1041041f, 0x860820822861860, 0x87654319)]
def childPack_18_20 : List GatePacket := [(false, 0x7c07c0, 0x860820862861860, 0x9876521), (false, 0x7c07c0, 0x860820862861860, 0x98765213)]
def childPack_18_22 : List GatePacket := [(false, 0x7c07c0, 0x860820862861860, 0x98765214), (false, 0x1f0007c0, 0x860820862861860, 0x9876421)]
def childPack_18_24 : List GatePacket := [(false, 0x1f0007c0, 0x860820862861860, 0x98764213), (false, 0x1f0007c0, 0x860820862861860, 0x98764215)]
def childPack_18_26 : List GatePacket := [(false, 0x10417c1, 0x860820862861860, 0x9875421), (false, 0x10417c1, 0x860820862861860, 0x98754213)]
def childPack_18_28 : List GatePacket := [(false, 0x104107d0, 0x860820862861860, 0x8765421), (false, 0x104107d0, 0x860820862861860, 0x87654213)]
def childPack_18_30 : List GatePacket := [(false, 0x104107d0, 0x860820822861860, 0x87654219), (false, 0x1f7c0000, 0x860820862861860, 0x98763214)]
def childPack_18_32 : List GatePacket := [(false, 0x1f7c0000, 0x860820862861860, 0x98763215), (false, 0x47c4104, 0x860820862861860, 0x97653214)]
def childPack_18_34 : List GatePacket := [(false, 0x107d0410, 0x860820822861860, 0x87653219), (false, 0x1f041041, 0x860820862861860, 0x9874321)]
def childPack_18_36 : List GatePacket := [(false, 0x1f041041, 0x860820862861860, 0x98743215), (false, 0x11451451, 0x860820822861860, 0x87543219)]
def childPack_18_38 : List GatePacket := [(false, 0x12492492, 0x860820822861860, 0x86543219), (false, 0x14514514, 0x860820822861860, 0x76543219)]
def childPack_18_40 : List GatePacket := [(true, 0x1f7df000, 0x860820862861860, 0x98765432), (true, 0x1f7df7c0, 0x860820862861860, 0x98765431)]
def childPack_18_42 : List GatePacket := [(true, 0x1f7df01f, 0x860820862861860, 0x98765421), (true, 0x1f01f7df, 0x860820862861860, 0x98765321)]
def childPack_18_44 : List GatePacket := [(true, 0x7df7df, 0x860820862861860, 0x98764321), (true, 0xf3cf3cf, 0x860820822861860, 0x87654321)]

def restore_18 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_18.2.ws cell target lanes ticket

def childGroups_18 : List (List GatePacket) := [childPack_18_0, childPack_18_2, childPack_18_4, childPack_18_6, childPack_18_8, childPack_18_10, childPack_18_12, childPack_18_14, childPack_18_16, childPack_18_18, childPack_18_20, childPack_18_22, childPack_18_24, childPack_18_26, childPack_18_28, childPack_18_30, childPack_18_32, childPack_18_34, childPack_18_36, childPack_18_38, childPack_18_40, childPack_18_42, childPack_18_44]

def childReject_18 (ticket : GatePacket) : Bool :=
  let s := restore_18 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_18 : childGroups_18.flatten.map restore_18 = restart_18 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_18_0 : childPack_18_0.all childReject_18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_18_2 : childPack_18_2.all childReject_18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_18_4 : childPack_18_4.all childReject_18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_18_6 : childPack_18_6.all childReject_18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_18_8 : childPack_18_8.all childReject_18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_18_10 : childPack_18_10.all childReject_18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_18_12 : childPack_18_12.all childReject_18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_18_14 : childPack_18_14.all childReject_18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_18_16 : childPack_18_16.all childReject_18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_18_18 : childPack_18_18.all childReject_18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_18_20 : childPack_18_20.all childReject_18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_18_22 : childPack_18_22.all childReject_18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_18_24 : childPack_18_24.all childReject_18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_18_26 : childPack_18_26.all childReject_18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_18_28 : childPack_18_28.all childReject_18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_18_30 : childPack_18_30.all childReject_18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_18_32 : childPack_18_32.all childReject_18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_18_34 : childPack_18_34.all childReject_18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_18_36 : childPack_18_36.all childReject_18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_18_38 : childPack_18_38.all childReject_18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_18_40 : childPack_18_40.all childReject_18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_18_42 : childPack_18_42.all childReject_18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_18_44 : childPack_18_44.all childReject_18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_18 : restart_18.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 c.1 c.2) = true := by
  rw [← child_frontier_18]
  have checks : childGroups_18.all (fun g => g.all childReject_18) = true := by
    simp only [childGroups_18, List.all_cons, List.all_nil, verified_childPack_18_0, verified_childPack_18_2, verified_childPack_18_4, verified_childPack_18_6, verified_childPack_18_8, verified_childPack_18_10, verified_childPack_18_12, verified_childPack_18_14, verified_childPack_18_16, verified_childPack_18_18, verified_childPack_18_20, verified_childPack_18_22, verified_childPack_18_24, verified_childPack_18_26, verified_childPack_18_28, verified_childPack_18_30, verified_childPack_18_32, verified_childPack_18_34, verified_childPack_18_36, verified_childPack_18_38, verified_childPack_18_40, verified_childPack_18_42, verified_childPack_18_44, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_18 : isGoalW target stalledParent_18.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_18 : batchCompute 11 (packetGroup_3.getD 3 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8 stalledParent_18
    missedGoal_18 children_done_18

end PEqualNP.Lease125030FastLower.FirstOmitOne
