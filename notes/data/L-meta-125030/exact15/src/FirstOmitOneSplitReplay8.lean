import FirstOmitOneSplitData
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_8_0 : List GatePacket := [(false, 0x1f0007df, 0x8208208a1861860, 0x9876532), (false, 0x1f0007df, 0x8208208a1861860, 0x98765321)]
def childPack_8_2 : List GatePacket := [(false, 0x1f0007df, 0x8208208a1861860, 0x98765324), (false, 0x1f7c07c0, 0x8208208a1861860, 0x9876432)]
def childPack_8_4 : List GatePacket := [(false, 0x1f7c07c0, 0x8208208a1861860, 0x98764321), (false, 0x1f7c07c0, 0x8208208a1861860, 0x98764325)]
def childPack_8_6 : List GatePacket := [(false, 0x1f7c0000, 0x8208208a1861860, 0x9876421), (false, 0x1f7c0000, 0x8208208a1861860, 0x98764213)]
def childPack_8_8 : List GatePacket := [(false, 0x1f7c0000, 0x8208208a1861860, 0x98764215), (false, 0x1f082082, 0x8208208a1861860, 0x9865421)]
def childPack_8_10 : List GatePacket := [(false, 0x1f082082, 0x8208208a1861860, 0x98654213), (false, 0x1f104104, 0x8208208a1861860, 0x9765421)]
def childPack_8_12 : List GatePacket := [(false, 0x1f104104, 0x8208208a1861860, 0x97654213), (true, 0x7df01f, 0x8208208a1861860, 0x98765432)]
def childPack_8_14 : List GatePacket := [(true, 0x1f7df01f, 0x8208208a1861860, 0x98765431), (true, 0x1f7df7c0, 0x8208208a1861860, 0x98765321)]
def childPack_8_16 : List GatePacket := [(true, 0x1f01f7df, 0x8208208a1861860, 0x98764321)]

def restore_8 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_8.2.ws cell target lanes ticket

def childGroups_8 : List (List GatePacket) := [childPack_8_0, childPack_8_2, childPack_8_4, childPack_8_6, childPack_8_8, childPack_8_10, childPack_8_12, childPack_8_14, childPack_8_16]

def childReject_8 (ticket : GatePacket) : Bool :=
  let s := restore_8 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_8 : childGroups_8.flatten.map restore_8 = restart_8 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_8_0 : childPack_8_0.all childReject_8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_8_2 : childPack_8_2.all childReject_8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_8_4 : childPack_8_4.all childReject_8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_8_6 : childPack_8_6.all childReject_8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_8_8 : childPack_8_8.all childReject_8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_8_10 : childPack_8_10.all childReject_8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_8_12 : childPack_8_12.all childReject_8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_8_14 : childPack_8_14.all childReject_8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_8_16 : childPack_8_16.all childReject_8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_8 : restart_8.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 c.1 c.2) = true := by
  rw [← child_frontier_8]
  have checks : childGroups_8.all (fun g => g.all childReject_8) = true := by
    simp only [childGroups_8, List.all_cons, List.all_nil, verified_childPack_8_0, verified_childPack_8_2, verified_childPack_8_4, verified_childPack_8_6, verified_childPack_8_8, verified_childPack_8_10, verified_childPack_8_12, verified_childPack_8_14, verified_childPack_8_16, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_8 : isGoalW target stalledParent_8.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_8 : batchCompute 11 (packetGroup_1.getD 3 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8 stalledParent_8
    missedGoal_8 children_done_8

end PEqualNP.Lease125030FastLower.FirstOmitOne
