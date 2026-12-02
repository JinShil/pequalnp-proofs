import FirstOmitOneSplitData
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_11_0 : List GatePacket := [(false, 0x17c105f, 0x8208208a1861860, 0x87654231), (false, 0x17c17c1, 0x8208208a1861860, 0x8765324)]
def childPack_11_2 : List GatePacket := [(false, 0x17c17c1, 0x8208208a1861860, 0x87653241), (false, 0x1f7c1041, 0x8208208a1861860, 0x8764321)]
def childPack_11_4 : List GatePacket := [(false, 0x1f7c1041, 0x8208208a1861860, 0x87643251), (false, 0x37c30c3, 0x8208208a1861860, 0x8754321)]
def childPack_11_6 : List GatePacket := [(false, 0x1f7c0000, 0x8208208a1861860, 0x876431), (false, 0x1f7c0000, 0x8208208a1861860, 0x8764312)]
def childPack_11_8 : List GatePacket := [(false, 0x1f7c0000, 0x8208208a1861860, 0x8764315), (false, 0x1f7c0000, 0x8208208a1861860, 0x87643152)]
def childPack_11_10 : List GatePacket := [(false, 0x27c2082, 0x8208208a1861860, 0x875431), (false, 0x27c2082, 0x8208208a1861860, 0x8754312)]
def childPack_11_12 : List GatePacket := [(false, 0x1f00001f, 0x8208208a1861860, 0x8764213), (false, 0x1f00001f, 0x8208208a1861860, 0x8764215)]
def childPack_11_14 : List GatePacket := [(false, 0x1f00001f, 0x8208208a1861860, 0x87642153), (false, 0x410411f, 0x8208208a1861860, 0x865421)]
def childPack_11_16 : List GatePacket := [(false, 0x410411f, 0x8208208a1861860, 0x8654213), (false, 0x820821f, 0x8208208a1861860, 0x765421)]
def childPack_11_18 : List GatePacket := [(false, 0x820821f, 0x8208208a1861860, 0x7654213), (false, 0x1f0007c0, 0x8208208a1861860, 0x8763214)]
def childPack_11_20 : List GatePacket := [(false, 0x1f0007c0, 0x8208208a1861860, 0x8763215), (false, 0x1f0007c0, 0x8208208a1861860, 0x87632154)]
def childPack_11_22 : List GatePacket := [(false, 0x82087c8, 0x8208208a1861860, 0x7653214), (false, 0x1f082082, 0x8208208a1861860, 0x8743215)]
def childPack_11_24 : List GatePacket := [(false, 0x1f104104, 0x8208208a1861860, 0x8643215), (true, 0x1e01e79e, 0x8208208a1861860, 0x8765432)]
def childPack_11_26 : List GatePacket := [(true, 0x1e01e79e, 0x8208208a1861860, 0x87654321), (true, 0x1f01f7df, 0x8208208a1861860, 0x8765431)]
def childPack_11_28 : List GatePacket := [(true, 0x1f01f7df, 0x8208208a1861860, 0x87654312), (true, 0x1f7df7c0, 0x8208208a1861860, 0x8765421)]
def childPack_11_30 : List GatePacket := [(true, 0x1f7df7c0, 0x8208208a1861860, 0x87654213), (true, 0x1f7df01f, 0x8208208a1861860, 0x8765321)]
def childPack_11_32 : List GatePacket := [(true, 0x1f7df01f, 0x8208208a1861860, 0x87653214)]

def restore_11 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_11.2.ws cell target lanes ticket

def childGroups_11 : List (List GatePacket) := [childPack_11_0, childPack_11_2, childPack_11_4, childPack_11_6, childPack_11_8, childPack_11_10, childPack_11_12, childPack_11_14, childPack_11_16, childPack_11_18, childPack_11_20, childPack_11_22, childPack_11_24, childPack_11_26, childPack_11_28, childPack_11_30, childPack_11_32]

def childReject_11 (ticket : GatePacket) : Bool :=
  let s := restore_11 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_11 : childGroups_11.flatten.map restore_11 = restart_11 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_11_0 : childPack_11_0.all childReject_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_11_2 : childPack_11_2.all childReject_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_11_4 : childPack_11_4.all childReject_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_11_6 : childPack_11_6.all childReject_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_11_8 : childPack_11_8.all childReject_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_11_10 : childPack_11_10.all childReject_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_11_12 : childPack_11_12.all childReject_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_11_14 : childPack_11_14.all childReject_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_11_16 : childPack_11_16.all childReject_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_11_18 : childPack_11_18.all childReject_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_11_20 : childPack_11_20.all childReject_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_11_22 : childPack_11_22.all childReject_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_11_24 : childPack_11_24.all childReject_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_11_26 : childPack_11_26.all childReject_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_11_28 : childPack_11_28.all childReject_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_11_30 : childPack_11_30.all childReject_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_11_32 : childPack_11_32.all childReject_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_11 : restart_11.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 c.1 c.2) = true := by
  rw [← child_frontier_11]
  have checks : childGroups_11.all (fun g => g.all childReject_11) = true := by
    simp only [childGroups_11, List.all_cons, List.all_nil, verified_childPack_11_0, verified_childPack_11_2, verified_childPack_11_4, verified_childPack_11_6, verified_childPack_11_8, verified_childPack_11_10, verified_childPack_11_12, verified_childPack_11_14, verified_childPack_11_16, verified_childPack_11_18, verified_childPack_11_20, verified_childPack_11_22, verified_childPack_11_24, verified_childPack_11_26, verified_childPack_11_28, verified_childPack_11_30, verified_childPack_11_32, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_11 : isGoalW target stalledParent_11.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_11 : batchCompute 11 (packetGroup_2.getD 1 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8 stalledParent_11
    missedGoal_11 children_done_11

end PEqualNP.Lease125030FastLower.FirstOmitOne
