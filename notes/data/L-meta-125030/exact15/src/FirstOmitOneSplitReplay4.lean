import FirstOmitOneSplitData
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_4_0 : List GatePacket := [(false, 0x7c07df, 0x8208208a1861860, 0x8765421), (false, 0x7c07df, 0x8208208a1861860, 0x8765423)]
def childPack_4_2 : List GatePacket := [(false, 0x7c07df, 0x8208208a1861860, 0x87654231), (false, 0x1f7c001f, 0x8208208a1861860, 0x8765321)]
def childPack_4_4 : List GatePacket := [(false, 0x1f7c001f, 0x8208208a1861860, 0x8765324), (false, 0x1f7c001f, 0x8208208a1861860, 0x87653241)]
def childPack_4_6 : List GatePacket := [(false, 0x7c07c0, 0x8208208a1861860, 0x876541), (false, 0x7c07c0, 0x8208208a1861860, 0x8765412)]
def childPack_4_8 : List GatePacket := [(false, 0x7c07c0, 0x8208208a1861860, 0x8765413), (false, 0x7c07c0, 0x8208208a1861860, 0x87654132)]
def childPack_4_10 : List GatePacket := [(false, 0x1f7c0000, 0x8208208a1861860, 0x876531), (false, 0x1f7c0000, 0x8208208a1861860, 0x8765312)]
def childPack_4_12 : List GatePacket := [(false, 0x1f7c0000, 0x8208208a1861860, 0x8765314), (false, 0x1f7c0000, 0x8208208a1861860, 0x87653142)]
def childPack_4_14 : List GatePacket := [(false, 0x17c1041, 0x8208208a1861860, 0x8764312), (false, 0x27c2082, 0x8208208a1861860, 0x8754312)]
def childPack_4_16 : List GatePacket := [(false, 0x1f0007c0, 0x8208208a1861860, 0x8765213), (false, 0x1f0007c0, 0x8208208a1861860, 0x8765214)]
def childPack_4_18 : List GatePacket := [(false, 0x1f0007c0, 0x8208208a1861860, 0x87652143), (false, 0x10417c1, 0x8208208a1861860, 0x8764213)]
def childPack_4_20 : List GatePacket := [(false, 0x82087c8, 0x8208208a1861860, 0x7654213), (false, 0x1f082082, 0x8208208a1861860, 0x8753214)]
def childPack_4_22 : List GatePacket := [(false, 0x1f104104, 0x8208208a1861860, 0x8653214), (true, 0x1f01f7c0, 0x8208208a1861860, 0x8765432)]
def childPack_4_24 : List GatePacket := [(true, 0x1f01f7c0, 0x8208208a1861860, 0x87654321), (true, 0x1f01f7df, 0x8208208a1861860, 0x8765431)]
def childPack_4_26 : List GatePacket := [(true, 0x1f01f7df, 0x8208208a1861860, 0x87654312), (true, 0x1f7df01f, 0x8208208a1861860, 0x8765421)]
def childPack_4_28 : List GatePacket := [(true, 0x1f7df01f, 0x8208208a1861860, 0x87654213), (true, 0x7df7df, 0x8208208a1861860, 0x8765321)]
def childPack_4_30 : List GatePacket := [(true, 0x7df7df, 0x8208208a1861860, 0x87653214)]

def restore_4 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_4.2.ws cell target lanes ticket

def childGroups_4 : List (List GatePacket) := [childPack_4_0, childPack_4_2, childPack_4_4, childPack_4_6, childPack_4_8, childPack_4_10, childPack_4_12, childPack_4_14, childPack_4_16, childPack_4_18, childPack_4_20, childPack_4_22, childPack_4_24, childPack_4_26, childPack_4_28, childPack_4_30]

def childReject_4 (ticket : GatePacket) : Bool :=
  let s := restore_4 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_4 : childGroups_4.flatten.map restore_4 = restart_4 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_4_0 : childPack_4_0.all childReject_4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_4_2 : childPack_4_2.all childReject_4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_4_4 : childPack_4_4.all childReject_4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_4_6 : childPack_4_6.all childReject_4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_4_8 : childPack_4_8.all childReject_4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_4_10 : childPack_4_10.all childReject_4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_4_12 : childPack_4_12.all childReject_4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_4_14 : childPack_4_14.all childReject_4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_4_16 : childPack_4_16.all childReject_4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_4_18 : childPack_4_18.all childReject_4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_4_20 : childPack_4_20.all childReject_4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_4_22 : childPack_4_22.all childReject_4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_4_24 : childPack_4_24.all childReject_4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_4_26 : childPack_4_26.all childReject_4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_4_28 : childPack_4_28.all childReject_4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_4_30 : childPack_4_30.all childReject_4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_4 : restart_4.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 c.1 c.2) = true := by
  rw [← child_frontier_4]
  have checks : childGroups_4.all (fun g => g.all childReject_4) = true := by
    simp only [childGroups_4, List.all_cons, List.all_nil, verified_childPack_4_0, verified_childPack_4_2, verified_childPack_4_4, verified_childPack_4_6, verified_childPack_4_8, verified_childPack_4_10, verified_childPack_4_12, verified_childPack_4_14, verified_childPack_4_16, verified_childPack_4_18, verified_childPack_4_20, verified_childPack_4_22, verified_childPack_4_24, verified_childPack_4_26, verified_childPack_4_28, verified_childPack_4_30, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_4 : isGoalW target stalledParent_4.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_4 : batchCompute 11 (packetGroup_0.getD 4 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8 stalledParent_4
    missedGoal_4 children_done_4

end PEqualNP.Lease125030FastLower.FirstOmitOne
