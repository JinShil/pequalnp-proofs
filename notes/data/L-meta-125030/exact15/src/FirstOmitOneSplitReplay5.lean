import FirstOmitOneSplitData
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_5_0 : List GatePacket := [(false, 0x7c07df, 0x8208208a1861860, 0x9876532), (false, 0x7c07df, 0x8208208a1861860, 0x98765321)]
def childPack_5_2 : List GatePacket := [(false, 0x7c07df, 0x8208208a1861860, 0x98765324), (false, 0x1f7c001f, 0x8208208a1861860, 0x9876432)]
def childPack_5_4 : List GatePacket := [(false, 0x1f7c001f, 0x8208208a1861860, 0x98764321), (false, 0x1f7c001f, 0x8208208a1861860, 0x98764325)]
def childPack_5_6 : List GatePacket := [(false, 0x1f00001f, 0x8208208a1861860, 0x9876431), (false, 0x1f00001f, 0x8208208a1861860, 0x98764312)]
def childPack_5_8 : List GatePacket := [(false, 0x1f00001f, 0x8208208a1861860, 0x98764315), (false, 0x410411f, 0x8208208a1861860, 0x9765431)]
def childPack_5_10 : List GatePacket := [(false, 0x410411f, 0x8208208a1861860, 0x97654312), (false, 0x820821f, 0x8208208a1861860, 0x8765431)]
def childPack_5_12 : List GatePacket := [(false, 0x820821f, 0x8208208a1861860, 0x87654312), (false, 0x7c07c0, 0x8208208a1861860, 0x9876521)]
def childPack_5_14 : List GatePacket := [(false, 0x7c07c0, 0x8208208a1861860, 0x98765213), (false, 0x7c07c0, 0x8208208a1861860, 0x98765214)]
def childPack_5_16 : List GatePacket := [(false, 0x1f7c0000, 0x8208208a1861860, 0x9876421), (false, 0x1f7c0000, 0x8208208a1861860, 0x98764213)]
def childPack_5_18 : List GatePacket := [(false, 0x1f7c0000, 0x8208208a1861860, 0x98764215), (false, 0x17c1041, 0x8208208a1861860, 0x9875421)]
def childPack_5_20 : List GatePacket := [(false, 0x17c1041, 0x8208208a1861860, 0x98754213), (false, 0x27c2082, 0x8208208a1861860, 0x9865421)]
def childPack_5_22 : List GatePacket := [(false, 0x27c2082, 0x8208208a1861860, 0x98654213), (false, 0x1f0007c0, 0x8208208a1861860, 0x98763214)]
def childPack_5_24 : List GatePacket := [(false, 0x1f0007c0, 0x8208208a1861860, 0x98763215), (false, 0x10417c1, 0x8208208a1861860, 0x98753214)]
def childPack_5_26 : List GatePacket := [(false, 0x82087c8, 0x8208208a1861860, 0x87653214), (false, 0x1f082082, 0x8208208a1861860, 0x98643215)]
def childPack_5_28 : List GatePacket := [(false, 0x1f104104, 0x8208208a1861860, 0x97643215), (true, 0x1f01f7c0, 0x8208208a1861860, 0x98765432)]
def childPack_5_30 : List GatePacket := [(true, 0x1f7df7c0, 0x8208208a1861860, 0x98765431), (true, 0x1f01f7df, 0x8208208a1861860, 0x98765421)]
def childPack_5_32 : List GatePacket := [(true, 0x1f7df01f, 0x8208208a1861860, 0x98765321), (true, 0x7df7df, 0x8208208a1861860, 0x98764321)]

def restore_5 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_5.2.ws cell target lanes ticket

def childGroups_5 : List (List GatePacket) := [childPack_5_0, childPack_5_2, childPack_5_4, childPack_5_6, childPack_5_8, childPack_5_10, childPack_5_12, childPack_5_14, childPack_5_16, childPack_5_18, childPack_5_20, childPack_5_22, childPack_5_24, childPack_5_26, childPack_5_28, childPack_5_30, childPack_5_32]

def childReject_5 (ticket : GatePacket) : Bool :=
  let s := restore_5 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_5 : childGroups_5.flatten.map restore_5 = restart_5 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_5_0 : childPack_5_0.all childReject_5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_5_2 : childPack_5_2.all childReject_5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_5_4 : childPack_5_4.all childReject_5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_5_6 : childPack_5_6.all childReject_5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_5_8 : childPack_5_8.all childReject_5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_5_10 : childPack_5_10.all childReject_5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_5_12 : childPack_5_12.all childReject_5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_5_14 : childPack_5_14.all childReject_5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_5_16 : childPack_5_16.all childReject_5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_5_18 : childPack_5_18.all childReject_5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_5_20 : childPack_5_20.all childReject_5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_5_22 : childPack_5_22.all childReject_5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_5_24 : childPack_5_24.all childReject_5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_5_26 : childPack_5_26.all childReject_5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_5_28 : childPack_5_28.all childReject_5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_5_30 : childPack_5_30.all childReject_5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_5_32 : childPack_5_32.all childReject_5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_5 : restart_5.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 c.1 c.2) = true := by
  rw [← child_frontier_5]
  have checks : childGroups_5.all (fun g => g.all childReject_5) = true := by
    simp only [childGroups_5, List.all_cons, List.all_nil, verified_childPack_5_0, verified_childPack_5_2, verified_childPack_5_4, verified_childPack_5_6, verified_childPack_5_8, verified_childPack_5_10, verified_childPack_5_12, verified_childPack_5_14, verified_childPack_5_16, verified_childPack_5_18, verified_childPack_5_20, verified_childPack_5_22, verified_childPack_5_24, verified_childPack_5_26, verified_childPack_5_28, verified_childPack_5_30, verified_childPack_5_32, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_5 : isGoalW target stalledParent_5.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_5 : batchCompute 11 (packetGroup_1.getD 0 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8 stalledParent_5
    missedGoal_5 children_done_5

end PEqualNP.Lease125030FastLower.FirstOmitOne
