import FirstOmitOneSplitData
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_10_0 : List GatePacket := [(false, 0x17c105f, 0x8208208a1861860, 0x7654321), (false, 0x17c17c1, 0x8208208a1861860, 0x765423)]
def childPack_10_2 : List GatePacket := [(false, 0x17c17c1, 0x8208208a1861860, 0x7654231), (false, 0x1f7c1041, 0x8208208a1861860, 0x765321)]
def childPack_10_4 : List GatePacket := [(false, 0x1f7c1041, 0x8208208a1861860, 0x7653241), (false, 0x37c30c3, 0x8208208a1861860, 0x764321)]
def childPack_10_6 : List GatePacket := [(false, 0x1f00001f, 0x8208208a1861860, 0x765312), (false, 0x1f00001f, 0x8208208a1861860, 0x765314)]
def childPack_10_8 : List GatePacket := [(false, 0x1f00001f, 0x8208208a1861860, 0x7653142), (false, 0x410411f, 0x8208208a1861860, 0x75431)]
def childPack_10_10 : List GatePacket := [(false, 0x410411f, 0x8208208a1861860, 0x754312), (false, 0x820821f, 0x8208208a1861860, 0x65431)]
def childPack_10_12 : List GatePacket := [(false, 0x820821f, 0x8208208a1861860, 0x654312), (false, 0x1f0007c0, 0x8208208a1861860, 0x765213)]
def childPack_10_14 : List GatePacket := [(false, 0x1f0007c0, 0x8208208a1861860, 0x765214), (false, 0x1f0007c0, 0x8208208a1861860, 0x7652143)]
def childPack_10_16 : List GatePacket := [(false, 0x82087c8, 0x8208208a1861860, 0x654213), (false, 0x1f082082, 0x8208208a1861860, 0x763214)]
def childPack_10_18 : List GatePacket := [(false, 0x1f104104, 0x8208208a1861860, 0x753214), (true, 0x1e01e79e, 0x8208208a1861860, 0x765432)]
def childPack_10_20 : List GatePacket := [(true, 0x1e01e79e, 0x8208208a1861860, 0x7654321), (true, 0x1f7df7c0, 0x8208208a1861860, 0x765431)]
def childPack_10_22 : List GatePacket := [(true, 0x1f7df7c0, 0x8208208a1861860, 0x7654312), (true, 0x1f7df01f, 0x8208208a1861860, 0x765421)]
def childPack_10_24 : List GatePacket := [(true, 0x1f7df01f, 0x8208208a1861860, 0x7654213)]

def restore_10 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_10.2.ws cell target lanes ticket

def childGroups_10 : List (List GatePacket) := [childPack_10_0, childPack_10_2, childPack_10_4, childPack_10_6, childPack_10_8, childPack_10_10, childPack_10_12, childPack_10_14, childPack_10_16, childPack_10_18, childPack_10_20, childPack_10_22, childPack_10_24]

def childReject_10 (ticket : GatePacket) : Bool :=
  let s := restore_10 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_10 : childGroups_10.flatten.map restore_10 = restart_10 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_10_0 : childPack_10_0.all childReject_10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_10_2 : childPack_10_2.all childReject_10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_10_4 : childPack_10_4.all childReject_10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_10_6 : childPack_10_6.all childReject_10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_10_8 : childPack_10_8.all childReject_10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_10_10 : childPack_10_10.all childReject_10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_10_12 : childPack_10_12.all childReject_10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_10_14 : childPack_10_14.all childReject_10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_10_16 : childPack_10_16.all childReject_10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_10_18 : childPack_10_18.all childReject_10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_10_20 : childPack_10_20.all childReject_10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_10_22 : childPack_10_22.all childReject_10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_10_24 : childPack_10_24.all childReject_10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_10 : restart_10.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 c.1 c.2) = true := by
  rw [← child_frontier_10]
  have checks : childGroups_10.all (fun g => g.all childReject_10) = true := by
    simp only [childGroups_10, List.all_cons, List.all_nil, verified_childPack_10_0, verified_childPack_10_2, verified_childPack_10_4, verified_childPack_10_6, verified_childPack_10_8, verified_childPack_10_10, verified_childPack_10_12, verified_childPack_10_14, verified_childPack_10_16, verified_childPack_10_18, verified_childPack_10_20, verified_childPack_10_22, verified_childPack_10_24, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_10 : isGoalW target stalledParent_10.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_10 : batchCompute 11 (packetGroup_2.getD 0 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8 stalledParent_10
    missedGoal_10 children_done_10

end PEqualNP.Lease125030FastLower.FirstOmitOne
