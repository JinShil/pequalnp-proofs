import PlainOneSplitData
namespace PEqualNP.Lease125030FastLower.PlainOne
open PEqualNP.Lease125030FastLower

def childPack_220_0 : List GatePacket := [(false, 0x1f0407c1, 0x20820820, 0x9876432), (false, 0x1f0807c2, 0x20820820, 0x9875432), (false, 0x1f1007c4, 0x20820820, 0x9865432), (false, 0x1f2007c8, 0x20820820, 0x9765432)]
def childPack_220_4 : List GatePacket := [(false, 0x1f4007d0, 0x20820820, 0x8765432), (false, 0x1f7c0000, 0x20820820, 0x9876531), (false, 0x1f7c0000, 0x20820820, 0x98765312), (false, 0x1f040041, 0x20820820, 0x98764312)]
def childPack_220_8 : List GatePacket := [(false, 0x1f080082, 0x20820820, 0x98754312), (false, 0x1f100104, 0x20820820, 0x98654312), (false, 0x1f200208, 0x20820820, 0x97654312), (false, 0x1f400410, 0x20820820, 0x8765431)]
def childPack_220_12 : List GatePacket := [(false, 0x1f400410, 0x20820820, 0x87654312)]

def restore_220 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_220.2.ws cell target lanes ticket

def childGroups_220 : List (List GatePacket) := [childPack_220_0, childPack_220_4, childPack_220_8, childPack_220_12]

def childReject_220 (ticket : GatePacket) : Bool :=
  let s := restore_220 ticket
  !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_220 : childGroups_220.flatten.map restore_220 = restart_220 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_220_0 : childPack_220_0.all childReject_220 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_220_4 : childPack_220_4.all childReject_220 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_220_8 : childPack_220_8.all childReject_220 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_220_12 : childPack_220_12.all childReject_220 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_220 : restart_220.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 c.1 c.2) = true := by
  rw [← child_frontier_220]
  have checks : childGroups_220.all (fun g => g.all childReject_220) = true := by
    simp only [childGroups_220, List.all_cons, List.all_nil, verified_childPack_220_0, verified_childPack_220_4, verified_childPack_220_8, verified_childPack_220_12, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_220 : isGoalW target stalledParent_220.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_220 : batchCompute 10 (packetGroup_44.getD 0 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 7 stalledParent_220
    missedGoal_220 children_done_220

end PEqualNP.Lease125030FastLower.PlainOne
