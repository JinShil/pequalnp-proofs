import FirstOmitOneSplitData
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_1_0 : List GatePacket := [(false, 0x7c07df, 0x8208208a1861860, 0x8765421), (false, 0x7c07df, 0x8208208a1861860, 0x8765423)]
def childPack_1_2 : List GatePacket := [(false, 0x7c07df, 0x8208208a1861860, 0x87654231), (false, 0x1f0007df, 0x8208208a1861860, 0x8765321)]
def childPack_1_4 : List GatePacket := [(false, 0x1f0007df, 0x8208208a1861860, 0x8765324), (false, 0x1f0007df, 0x8208208a1861860, 0x87653241)]
def childPack_1_6 : List GatePacket := [(false, 0x82087df, 0x8208208a1861860, 0x765432), (false, 0x82087df, 0x8208208a1861860, 0x7654321)]
def childPack_1_8 : List GatePacket := [(false, 0x7c07c0, 0x8208208a1861860, 0x876541), (false, 0x7c07c0, 0x8208208a1861860, 0x8765412)]
def childPack_1_10 : List GatePacket := [(false, 0x7c07c0, 0x8208208a1861860, 0x8765413), (false, 0x7c07c0, 0x8208208a1861860, 0x87654132)]
def childPack_1_12 : List GatePacket := [(false, 0x1f0007c0, 0x8208208a1861860, 0x876531), (false, 0x1f0007c0, 0x8208208a1861860, 0x8765312)]
def childPack_1_14 : List GatePacket := [(false, 0x1f0007c0, 0x8208208a1861860, 0x8765314), (false, 0x1f0007c0, 0x8208208a1861860, 0x87653142)]
def childPack_1_16 : List GatePacket := [(false, 0x10417c1, 0x8208208a1861860, 0x876431), (false, 0x10417c1, 0x8208208a1861860, 0x8764312)]
def childPack_1_18 : List GatePacket := [(false, 0x82087c8, 0x8208208a1861860, 0x7654312), (false, 0x1f7c0000, 0x8208208a1861860, 0x8765213)]
def childPack_1_20 : List GatePacket := [(false, 0x1f7c0000, 0x8208208a1861860, 0x8765214), (false, 0x1f7c0000, 0x8208208a1861860, 0x87652143)]
def childPack_1_22 : List GatePacket := [(false, 0x17c1041, 0x8208208a1861860, 0x876421), (false, 0x17c1041, 0x8208208a1861860, 0x8764213)]
def childPack_1_24 : List GatePacket := [(false, 0x27c2082, 0x8208208a1861860, 0x875421), (false, 0x27c2082, 0x8208208a1861860, 0x8754213)]
def childPack_1_26 : List GatePacket := [(false, 0x1f082082, 0x8208208a1861860, 0x8753214), (false, 0x1f104104, 0x8208208a1861860, 0x8653214)]
def childPack_1_28 : List GatePacket := [(true, 0x1f7df000, 0x8208208a1861860, 0x8765432), (true, 0x1f7df000, 0x8208208a1861860, 0x87654321)]
def childPack_1_30 : List GatePacket := [(true, 0x1f7df01f, 0x8208208a1861860, 0x8765431), (true, 0x1f7df01f, 0x8208208a1861860, 0x87654312)]
def childPack_1_32 : List GatePacket := [(true, 0x1f01f7df, 0x8208208a1861860, 0x8765421), (true, 0x1f01f7df, 0x8208208a1861860, 0x87654213)]
def childPack_1_34 : List GatePacket := [(true, 0x7df7df, 0x8208208a1861860, 0x8765321), (true, 0x7df7df, 0x8208208a1861860, 0x87653214)]

def restore_1 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_1.2.ws cell target lanes ticket

def childGroups_1 : List (List GatePacket) := [childPack_1_0, childPack_1_2, childPack_1_4, childPack_1_6, childPack_1_8, childPack_1_10, childPack_1_12, childPack_1_14, childPack_1_16, childPack_1_18, childPack_1_20, childPack_1_22, childPack_1_24, childPack_1_26, childPack_1_28, childPack_1_30, childPack_1_32, childPack_1_34]

def childReject_1 (ticket : GatePacket) : Bool :=
  let s := restore_1 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_1 : childGroups_1.flatten.map restore_1 = restart_1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_1_0 : childPack_1_0.all childReject_1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_1_2 : childPack_1_2.all childReject_1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_1_4 : childPack_1_4.all childReject_1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_1_6 : childPack_1_6.all childReject_1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_1_8 : childPack_1_8.all childReject_1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_1_10 : childPack_1_10.all childReject_1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_1_12 : childPack_1_12.all childReject_1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_1_14 : childPack_1_14.all childReject_1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_1_16 : childPack_1_16.all childReject_1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_1_18 : childPack_1_18.all childReject_1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_1_20 : childPack_1_20.all childReject_1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_1_22 : childPack_1_22.all childReject_1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_1_24 : childPack_1_24.all childReject_1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_1_26 : childPack_1_26.all childReject_1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_1_28 : childPack_1_28.all childReject_1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_1_30 : childPack_1_30.all childReject_1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_1_32 : childPack_1_32.all childReject_1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_1_34 : childPack_1_34.all childReject_1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_1 : restart_1.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 c.1 c.2) = true := by
  rw [← child_frontier_1]
  have checks : childGroups_1.all (fun g => g.all childReject_1) = true := by
    simp only [childGroups_1, List.all_cons, List.all_nil, verified_childPack_1_0, verified_childPack_1_2, verified_childPack_1_4, verified_childPack_1_6, verified_childPack_1_8, verified_childPack_1_10, verified_childPack_1_12, verified_childPack_1_14, verified_childPack_1_16, verified_childPack_1_18, verified_childPack_1_20, verified_childPack_1_22, verified_childPack_1_24, verified_childPack_1_26, verified_childPack_1_28, verified_childPack_1_30, verified_childPack_1_32, verified_childPack_1_34, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_1 : isGoalW target stalledParent_1.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_1 : batchCompute 11 (packetGroup_0.getD 1 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8 stalledParent_1
    missedGoal_1 children_done_1

end PEqualNP.Lease125030FastLower.FirstOmitOne
