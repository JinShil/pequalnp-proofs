import FirstOmitOneSplitData
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_26_0 : List GatePacket := [(false, 0x41047df, 0x860820862861860, 0x8765421), (false, 0x41047df, 0x860820862861860, 0x87654231)]
def childPack_26_2 : List GatePacket := [(false, 0x47c411f, 0x860820862861860, 0x8765324), (false, 0x47c411f, 0x860820862861860, 0x87653241)]
def childPack_26_4 : List GatePacket := [(false, 0x1f10411f, 0x860820862861860, 0x87643251), (false, 0x1451451f, 0x860820862861860, 0x7654321)]
def childPack_26_6 : List GatePacket := [(false, 0x1451451f, 0x860820822861860, 0x7654328), (false, 0x1451451f, 0x860820822861860, 0x76543281)]
def childPack_26_8 : List GatePacket := [(false, 0x1f00001f, 0x860820862861860, 0x8764312), (false, 0x1f00001f, 0x860820862861860, 0x8764315)]
def childPack_26_10 : List GatePacket := [(false, 0x1f00001f, 0x860820862861860, 0x87643152), (false, 0x1041041f, 0x860820862861860, 0x765431)]
def childPack_26_12 : List GatePacket := [(false, 0x1041041f, 0x860820862861860, 0x7654312), (false, 0x1041041f, 0x860820822861860, 0x7654318)]
def childPack_26_14 : List GatePacket := [(false, 0x1041041f, 0x860820822861860, 0x76543182), (false, 0x1f0007c0, 0x860820862861860, 0x8764213)]
def childPack_26_16 : List GatePacket := [(false, 0x1f0007c0, 0x860820862861860, 0x8764215), (false, 0x1f0007c0, 0x860820862861860, 0x87642153)]
def childPack_26_18 : List GatePacket := [(false, 0x104107d0, 0x860820862861860, 0x7654213), (false, 0x104107d0, 0x860820822861860, 0x76542183)]
def childPack_26_20 : List GatePacket := [(false, 0x1f7c0000, 0x860820862861860, 0x8763214), (false, 0x1f7c0000, 0x860820862861860, 0x8763215)]
def childPack_26_22 : List GatePacket := [(false, 0x1f7c0000, 0x860820862861860, 0x87632154), (false, 0x107d0410, 0x860820822861860, 0x7653218)]
def childPack_26_24 : List GatePacket := [(false, 0x107d0410, 0x860820822861860, 0x76532184), (false, 0x1f041041, 0x860820862861860, 0x874321)]
def childPack_26_26 : List GatePacket := [(false, 0x1f041041, 0x860820862861860, 0x8743215), (false, 0x1f410410, 0x860820822861860, 0x76432185)]
def childPack_26_28 : List GatePacket := [(false, 0x11451451, 0x860820822861860, 0x7543218), (false, 0x12492492, 0x860820822861860, 0x6543218)]
def childPack_26_30 : List GatePacket := [(true, 0x1b6db6c0, 0x860820862861860, 0x8765432), (true, 0x1b6db6c0, 0x860820862861860, 0x87654321)]
def childPack_26_32 : List GatePacket := [(true, 0x1f7df7c0, 0x860820862861860, 0x8765431), (true, 0x1f7df7c0, 0x860820862861860, 0x87654312)]
def childPack_26_34 : List GatePacket := [(true, 0x1f7df01f, 0x860820862861860, 0x8765421), (true, 0x1f7df01f, 0x860820862861860, 0x87654213)]
def childPack_26_36 : List GatePacket := [(true, 0x1f01f7df, 0x860820862861860, 0x8765321), (true, 0x1f01f7df, 0x860820862861860, 0x87653214)]
def childPack_26_38 : List GatePacket := [(true, 0xf3cf3cf, 0x860820822861860, 0x7654321)]

def restore_26 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_26.2.ws cell target lanes ticket

def childGroups_26 : List (List GatePacket) := [childPack_26_0, childPack_26_2, childPack_26_4, childPack_26_6, childPack_26_8, childPack_26_10, childPack_26_12, childPack_26_14, childPack_26_16, childPack_26_18, childPack_26_20, childPack_26_22, childPack_26_24, childPack_26_26, childPack_26_28, childPack_26_30, childPack_26_32, childPack_26_34, childPack_26_36, childPack_26_38]

def childReject_26 (ticket : GatePacket) : Bool :=
  let s := restore_26 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_26 : childGroups_26.flatten.map restore_26 = restart_26 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_26_0 : childPack_26_0.all childReject_26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_26_2 : childPack_26_2.all childReject_26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_26_4 : childPack_26_4.all childReject_26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_26_6 : childPack_26_6.all childReject_26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_26_8 : childPack_26_8.all childReject_26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_26_10 : childPack_26_10.all childReject_26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_26_12 : childPack_26_12.all childReject_26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_26_14 : childPack_26_14.all childReject_26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_26_16 : childPack_26_16.all childReject_26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_26_18 : childPack_26_18.all childReject_26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_26_20 : childPack_26_20.all childReject_26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_26_22 : childPack_26_22.all childReject_26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_26_24 : childPack_26_24.all childReject_26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_26_26 : childPack_26_26.all childReject_26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_26_28 : childPack_26_28.all childReject_26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_26_30 : childPack_26_30.all childReject_26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_26_32 : childPack_26_32.all childReject_26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_26_34 : childPack_26_34.all childReject_26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_26_36 : childPack_26_36.all childReject_26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_26_38 : childPack_26_38.all childReject_26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_26 : restart_26.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 c.1 c.2) = true := by
  rw [← child_frontier_26]
  have checks : childGroups_26.all (fun g => g.all childReject_26) = true := by
    simp only [childGroups_26, List.all_cons, List.all_nil, verified_childPack_26_0, verified_childPack_26_2, verified_childPack_26_4, verified_childPack_26_6, verified_childPack_26_8, verified_childPack_26_10, verified_childPack_26_12, verified_childPack_26_14, verified_childPack_26_16, verified_childPack_26_18, verified_childPack_26_20, verified_childPack_26_22, verified_childPack_26_24, verified_childPack_26_26, verified_childPack_26_28, verified_childPack_26_30, verified_childPack_26_32, verified_childPack_26_34, verified_childPack_26_36, verified_childPack_26_38, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_26 : isGoalW target stalledParent_26.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_26 : batchCompute 11 (packetGroup_5.getD 1 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8 stalledParent_26
    missedGoal_26 children_done_26

end PEqualNP.Lease125030FastLower.FirstOmitOne
