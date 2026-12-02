import FirstOmitOneSplitData
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_17_0 : List GatePacket := [(false, 0x7c07df, 0x860820862861860, 0x8765421), (false, 0x7c07df, 0x860820862861860, 0x8765423)]
def childPack_17_2 : List GatePacket := [(false, 0x7c07df, 0x860820862861860, 0x87654231), (false, 0x1f0007df, 0x860820862861860, 0x8765321)]
def childPack_17_4 : List GatePacket := [(false, 0x1f0007df, 0x860820862861860, 0x8765324), (false, 0x1f0007df, 0x860820862861860, 0x87653241)]
def childPack_17_6 : List GatePacket := [(false, 0x104107df, 0x860820862861860, 0x765432), (false, 0x104107df, 0x860820862861860, 0x7654321)]
def childPack_17_8 : List GatePacket := [(false, 0x104107df, 0x860820822861860, 0x7654328), (false, 0x104107df, 0x860820822861860, 0x76543281)]
def childPack_17_10 : List GatePacket := [(false, 0x7c07c0, 0x860820862861860, 0x876541), (false, 0x7c07c0, 0x860820862861860, 0x8765412)]
def childPack_17_12 : List GatePacket := [(false, 0x7c07c0, 0x860820862861860, 0x8765413), (false, 0x7c07c0, 0x860820862861860, 0x87654132)]
def childPack_17_14 : List GatePacket := [(false, 0x1f0007c0, 0x860820862861860, 0x876531), (false, 0x1f0007c0, 0x860820862861860, 0x8765312)]
def childPack_17_16 : List GatePacket := [(false, 0x1f0007c0, 0x860820862861860, 0x8765314), (false, 0x1f0007c0, 0x860820862861860, 0x87653142)]
def childPack_17_18 : List GatePacket := [(false, 0x10417c1, 0x860820862861860, 0x876431), (false, 0x10417c1, 0x860820862861860, 0x8764312)]
def childPack_17_20 : List GatePacket := [(false, 0x104107d0, 0x860820862861860, 0x7654312), (false, 0x104107d0, 0x860820822861860, 0x76543182)]
def childPack_17_22 : List GatePacket := [(false, 0x1f7c0000, 0x860820862861860, 0x8765213), (false, 0x1f7c0000, 0x860820862861860, 0x8765214)]
def childPack_17_24 : List GatePacket := [(false, 0x1f7c0000, 0x860820862861860, 0x87652143), (false, 0x47c4104, 0x860820862861860, 0x8654213)]
def childPack_17_26 : List GatePacket := [(false, 0x107d0410, 0x860820822861860, 0x7654218), (false, 0x107d0410, 0x860820822861860, 0x76542183)]
def childPack_17_28 : List GatePacket := [(false, 0x1f041041, 0x860820862861860, 0x876321), (false, 0x1f041041, 0x860820862861860, 0x8763214)]
def childPack_17_30 : List GatePacket := [(false, 0x1f410410, 0x860820822861860, 0x76532184), (false, 0x11451451, 0x860820822861860, 0x7643218)]
def childPack_17_32 : List GatePacket := [(false, 0x12492492, 0x860820822861860, 0x7543218), (false, 0x14514514, 0x860820822861860, 0x6543218)]
def childPack_17_34 : List GatePacket := [(true, 0x1f7df000, 0x860820862861860, 0x8765432), (true, 0x1f7df000, 0x860820862861860, 0x87654321)]
def childPack_17_36 : List GatePacket := [(true, 0x1f7df01f, 0x860820862861860, 0x8765431), (true, 0x1f7df01f, 0x860820862861860, 0x87654312)]
def childPack_17_38 : List GatePacket := [(true, 0x1f01f7df, 0x860820862861860, 0x8765421), (true, 0x1f01f7df, 0x860820862861860, 0x87654213)]
def childPack_17_40 : List GatePacket := [(true, 0x7df7df, 0x860820862861860, 0x8765321), (true, 0x7df7df, 0x860820862861860, 0x87653214)]
def childPack_17_42 : List GatePacket := [(true, 0xf3cf3cf, 0x860820822861860, 0x7654321)]

def restore_17 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_17.2.ws cell target lanes ticket

def childGroups_17 : List (List GatePacket) := [childPack_17_0, childPack_17_2, childPack_17_4, childPack_17_6, childPack_17_8, childPack_17_10, childPack_17_12, childPack_17_14, childPack_17_16, childPack_17_18, childPack_17_20, childPack_17_22, childPack_17_24, childPack_17_26, childPack_17_28, childPack_17_30, childPack_17_32, childPack_17_34, childPack_17_36, childPack_17_38, childPack_17_40, childPack_17_42]

def childReject_17 (ticket : GatePacket) : Bool :=
  let s := restore_17 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_17 : childGroups_17.flatten.map restore_17 = restart_17 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_17_0 : childPack_17_0.all childReject_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_17_2 : childPack_17_2.all childReject_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_17_4 : childPack_17_4.all childReject_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_17_6 : childPack_17_6.all childReject_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_17_8 : childPack_17_8.all childReject_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_17_10 : childPack_17_10.all childReject_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_17_12 : childPack_17_12.all childReject_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_17_14 : childPack_17_14.all childReject_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_17_16 : childPack_17_16.all childReject_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_17_18 : childPack_17_18.all childReject_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_17_20 : childPack_17_20.all childReject_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_17_22 : childPack_17_22.all childReject_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_17_24 : childPack_17_24.all childReject_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_17_26 : childPack_17_26.all childReject_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_17_28 : childPack_17_28.all childReject_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_17_30 : childPack_17_30.all childReject_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_17_32 : childPack_17_32.all childReject_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_17_34 : childPack_17_34.all childReject_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_17_36 : childPack_17_36.all childReject_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_17_38 : childPack_17_38.all childReject_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_17_40 : childPack_17_40.all childReject_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_17_42 : childPack_17_42.all childReject_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_17 : restart_17.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 c.1 c.2) = true := by
  rw [← child_frontier_17]
  have checks : childGroups_17.all (fun g => g.all childReject_17) = true := by
    simp only [childGroups_17, List.all_cons, List.all_nil, verified_childPack_17_0, verified_childPack_17_2, verified_childPack_17_4, verified_childPack_17_6, verified_childPack_17_8, verified_childPack_17_10, verified_childPack_17_12, verified_childPack_17_14, verified_childPack_17_16, verified_childPack_17_18, verified_childPack_17_20, verified_childPack_17_22, verified_childPack_17_24, verified_childPack_17_26, verified_childPack_17_28, verified_childPack_17_30, verified_childPack_17_32, verified_childPack_17_34, verified_childPack_17_36, verified_childPack_17_38, verified_childPack_17_40, verified_childPack_17_42, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_17 : isGoalW target stalledParent_17.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_17 : batchCompute 11 (packetGroup_3.getD 2 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8 stalledParent_17
    missedGoal_17 children_done_17

end PEqualNP.Lease125030FastLower.FirstOmitOne
