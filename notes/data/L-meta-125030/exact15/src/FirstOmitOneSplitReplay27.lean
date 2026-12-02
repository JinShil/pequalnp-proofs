import FirstOmitOneSplitData
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_27_0 : List GatePacket := [(false, 0x104107df, 0x860820862861860, 0x765432), (false, 0x104107df, 0x860820862861860, 0x7654321)]
def childPack_27_2 : List GatePacket := [(false, 0x107d041f, 0x860820862861860, 0x765421), (false, 0x107d041f, 0x860820862861860, 0x7654231)]
def childPack_27_4 : List GatePacket := [(false, 0x1f41041f, 0x860820862861860, 0x7653241), (false, 0x1451451f, 0x860820862861860, 0x654321)]
def childPack_27_6 : List GatePacket := [(false, 0x1f0007c0, 0x860820862861860, 0x765312), (false, 0x1f0007c0, 0x860820862861860, 0x765314)]
def childPack_27_8 : List GatePacket := [(false, 0x1f0007c0, 0x860820862861860, 0x7653142), (false, 0x1f7c0000, 0x860820862861860, 0x765213)]
def childPack_27_10 : List GatePacket := [(false, 0x1f7c0000, 0x860820862861860, 0x765214), (false, 0x1f7c0000, 0x860820862861860, 0x7652143)]
def childPack_27_12 : List GatePacket := [(false, 0x1f041041, 0x860820862861860, 0x76321), (false, 0x1f041041, 0x860820862861860, 0x763214)]
def childPack_27_14 : List GatePacket := [(true, 0xf3cf3c0, 0x860820862861860, 0x765432), (true, 0xf3cf3c0, 0x860820862861860, 0x7654321)]
def childPack_27_16 : List GatePacket := [(true, 0x1f7df01f, 0x860820862861860, 0x765431), (true, 0x1f7df01f, 0x860820862861860, 0x7654312)]
def childPack_27_18 : List GatePacket := [(true, 0x1f01f7df, 0x860820862861860, 0x765421), (true, 0x1f01f7df, 0x860820862861860, 0x7654213)]

def restore_27 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_27.2.ws cell target lanes ticket

def childGroups_27 : List (List GatePacket) := [childPack_27_0, childPack_27_2, childPack_27_4, childPack_27_6, childPack_27_8, childPack_27_10, childPack_27_12, childPack_27_14, childPack_27_16, childPack_27_18]

def childReject_27 (ticket : GatePacket) : Bool :=
  let s := restore_27 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_27 : childGroups_27.flatten.map restore_27 = restart_27 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_27_0 : childPack_27_0.all childReject_27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_27_2 : childPack_27_2.all childReject_27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_27_4 : childPack_27_4.all childReject_27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_27_6 : childPack_27_6.all childReject_27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_27_8 : childPack_27_8.all childReject_27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_27_10 : childPack_27_10.all childReject_27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_27_12 : childPack_27_12.all childReject_27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_27_14 : childPack_27_14.all childReject_27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_27_16 : childPack_27_16.all childReject_27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_27_18 : childPack_27_18.all childReject_27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_27 : restart_27.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 c.1 c.2) = true := by
  rw [← child_frontier_27]
  have checks : childGroups_27.all (fun g => g.all childReject_27) = true := by
    simp only [childGroups_27, List.all_cons, List.all_nil, verified_childPack_27_0, verified_childPack_27_2, verified_childPack_27_4, verified_childPack_27_6, verified_childPack_27_8, verified_childPack_27_10, verified_childPack_27_12, verified_childPack_27_14, verified_childPack_27_16, verified_childPack_27_18, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_27 : isGoalW target stalledParent_27.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_27 : batchCompute 11 (packetGroup_5.getD 2 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8 stalledParent_27
    missedGoal_27 children_done_27

end PEqualNP.Lease125030FastLower.FirstOmitOne
