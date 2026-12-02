import FirstOmitOneSplitData
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_21_0 : List GatePacket := [(false, 0x7c07df, 0x860820862861860, 0x9876532), (false, 0x7c07df, 0x860820862861860, 0x98765321)]
def childPack_21_2 : List GatePacket := [(false, 0x7c07df, 0x860820862861860, 0x98765324), (false, 0x1f7c001f, 0x860820862861860, 0x9876432)]
def childPack_21_4 : List GatePacket := [(false, 0x1f7c001f, 0x860820862861860, 0x98764321), (false, 0x1f7c001f, 0x860820862861860, 0x98764325)]
def childPack_21_6 : List GatePacket := [(false, 0x47c411f, 0x860820862861860, 0x9765432), (false, 0x47c411f, 0x860820862861860, 0x97654321)]
def childPack_21_8 : List GatePacket := [(false, 0x107d041f, 0x860820822861860, 0x87654329), (false, 0x1f00001f, 0x860820862861860, 0x9876431)]
def childPack_21_10 : List GatePacket := [(false, 0x1f00001f, 0x860820862861860, 0x98764312), (false, 0x1f00001f, 0x860820862861860, 0x98764315)]
def childPack_21_12 : List GatePacket := [(false, 0x410411f, 0x860820862861860, 0x9765431), (false, 0x410411f, 0x860820862861860, 0x97654312)]
def childPack_21_14 : List GatePacket := [(false, 0x1041041f, 0x860820862861860, 0x8765431), (false, 0x1041041f, 0x860820862861860, 0x87654312)]
def childPack_21_16 : List GatePacket := [(false, 0x1041041f, 0x860820822861860, 0x87654319), (false, 0x7c07c0, 0x860820862861860, 0x9876521)]
def childPack_21_18 : List GatePacket := [(false, 0x7c07c0, 0x860820862861860, 0x98765213), (false, 0x7c07c0, 0x860820862861860, 0x98765214)]
def childPack_21_20 : List GatePacket := [(false, 0x1f7c0000, 0x860820862861860, 0x9876421), (false, 0x1f7c0000, 0x860820862861860, 0x98764213)]
def childPack_21_22 : List GatePacket := [(false, 0x1f7c0000, 0x860820862861860, 0x98764215), (false, 0x47c4104, 0x860820862861860, 0x9765421)]
def childPack_21_24 : List GatePacket := [(false, 0x47c4104, 0x860820862861860, 0x97654213), (false, 0x107d0410, 0x860820822861860, 0x87654219)]
def childPack_21_26 : List GatePacket := [(false, 0x1f0007c0, 0x860820862861860, 0x98763214), (false, 0x1f0007c0, 0x860820862861860, 0x98763215)]
def childPack_21_28 : List GatePacket := [(false, 0x10417c1, 0x860820862861860, 0x98753214), (false, 0x104107d0, 0x860820862861860, 0x87653214)]
def childPack_21_30 : List GatePacket := [(false, 0x1f041041, 0x860820862861860, 0x9874321), (false, 0x1f041041, 0x860820862861860, 0x98743215)]
def childPack_21_32 : List GatePacket := [(false, 0x11451451, 0x860820822861860, 0x87543219), (false, 0x12492492, 0x860820822861860, 0x86543219)]
def childPack_21_34 : List GatePacket := [(false, 0x14514514, 0x860820822861860, 0x76543219), (true, 0x1f01f7c0, 0x860820862861860, 0x98765432)]
def childPack_21_36 : List GatePacket := [(true, 0x1f7df7c0, 0x860820862861860, 0x98765431), (true, 0x1f01f7df, 0x860820862861860, 0x98765421)]
def childPack_21_38 : List GatePacket := [(true, 0x1f7df01f, 0x860820862861860, 0x98765321), (true, 0x7df7df, 0x860820862861860, 0x98764321)]
def childPack_21_40 : List GatePacket := [(true, 0xf3cf3cf, 0x860820822861860, 0x87654321)]

def restore_21 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_21.2.ws cell target lanes ticket

def childGroups_21 : List (List GatePacket) := [childPack_21_0, childPack_21_2, childPack_21_4, childPack_21_6, childPack_21_8, childPack_21_10, childPack_21_12, childPack_21_14, childPack_21_16, childPack_21_18, childPack_21_20, childPack_21_22, childPack_21_24, childPack_21_26, childPack_21_28, childPack_21_30, childPack_21_32, childPack_21_34, childPack_21_36, childPack_21_38, childPack_21_40]

def childReject_21 (ticket : GatePacket) : Bool :=
  let s := restore_21 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_21 : childGroups_21.flatten.map restore_21 = restart_21 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_21_0 : childPack_21_0.all childReject_21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_21_2 : childPack_21_2.all childReject_21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_21_4 : childPack_21_4.all childReject_21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_21_6 : childPack_21_6.all childReject_21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_21_8 : childPack_21_8.all childReject_21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_21_10 : childPack_21_10.all childReject_21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_21_12 : childPack_21_12.all childReject_21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_21_14 : childPack_21_14.all childReject_21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_21_16 : childPack_21_16.all childReject_21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_21_18 : childPack_21_18.all childReject_21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_21_20 : childPack_21_20.all childReject_21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_21_22 : childPack_21_22.all childReject_21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_21_24 : childPack_21_24.all childReject_21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_21_26 : childPack_21_26.all childReject_21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_21_28 : childPack_21_28.all childReject_21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_21_30 : childPack_21_30.all childReject_21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_21_32 : childPack_21_32.all childReject_21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_21_34 : childPack_21_34.all childReject_21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_21_36 : childPack_21_36.all childReject_21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_21_38 : childPack_21_38.all childReject_21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_21_40 : childPack_21_40.all childReject_21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_21 : restart_21.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 c.1 c.2) = true := by
  rw [← child_frontier_21]
  have checks : childGroups_21.all (fun g => g.all childReject_21) = true := by
    simp only [childGroups_21, List.all_cons, List.all_nil, verified_childPack_21_0, verified_childPack_21_2, verified_childPack_21_4, verified_childPack_21_6, verified_childPack_21_8, verified_childPack_21_10, verified_childPack_21_12, verified_childPack_21_14, verified_childPack_21_16, verified_childPack_21_18, verified_childPack_21_20, verified_childPack_21_22, verified_childPack_21_24, verified_childPack_21_26, verified_childPack_21_28, verified_childPack_21_30, verified_childPack_21_32, verified_childPack_21_34, verified_childPack_21_36, verified_childPack_21_38, verified_childPack_21_40, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_21 : isGoalW target stalledParent_21.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_21 : batchCompute 11 (packetGroup_4.getD 1 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8 stalledParent_21
    missedGoal_21 children_done_21

end PEqualNP.Lease125030FastLower.FirstOmitOne
