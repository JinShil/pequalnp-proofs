import PlainOneSplitData
namespace PEqualNP.Lease125030FastLower.PlainOne
open PEqualNP.Lease125030FastLower

def childPack_229_0 : List GatePacket := [(false, 0x17c005f, 0x20820820, 0x9876542), (false, 0x17c005f, 0x20820820, 0x98765421), (false, 0x17c07c1, 0x20820820, 0x9876532), (false, 0x17c07c1, 0x20820820, 0x98765321)]
def childPack_229_4 : List GatePacket := [(false, 0x1f7c0041, 0x20820820, 0x9876432), (false, 0x1f7c0041, 0x20820820, 0x98764321), (false, 0x1f7c0041, 0x20820820, 0x98764325), (false, 0x1f7c0000, 0x20820820, 0x9876431)]
def childPack_229_8 : List GatePacket := [(false, 0x1f7c0000, 0x20820820, 0x98764312), (false, 0x1f7c0000, 0x20820820, 0x98764315), (false, 0x27c0082, 0x20820820, 0x9875431), (false, 0x27c0082, 0x20820820, 0x98754312)]
def childPack_229_12 : List GatePacket := [(false, 0x107c0410, 0x20820820, 0x8765431), (false, 0x107c0410, 0x20820820, 0x87654312), (false, 0x208009f, 0x20820820, 0x9875421), (false, 0x410011f, 0x20820820, 0x9865421)]
def childPack_229_16 : List GatePacket := [(false, 0x410011f, 0x20820820, 0x98654213), (false, 0x820021f, 0x20820820, 0x9765421), (false, 0x820021f, 0x20820820, 0x97654213), (false, 0x1040041f, 0x20820820, 0x8765421)]
def childPack_229_20 : List GatePacket := [(false, 0x1040041f, 0x20820820, 0x87654213), (false, 0x20807c2, 0x20820820, 0x9875321), (false, 0x20807c2, 0x20820820, 0x98753214), (false, 0x41007c4, 0x20820820, 0x9865321)]
def childPack_229_24 : List GatePacket := [(false, 0x41007c4, 0x20820820, 0x98653214), (false, 0x82007c8, 0x20820820, 0x9765321), (false, 0x104007d0, 0x20820820, 0x8765321), (false, 0x1f080082, 0x20820820, 0x9874321)]
def childPack_229_28 : List GatePacket := [(false, 0x1f100104, 0x20820820, 0x9864321), (false, 0x1f200208, 0x20820820, 0x9764321), (false, 0x1f200208, 0x20820820, 0x97643215), (false, 0x1f400410, 0x20820820, 0x8764321)]
def childPack_229_32 : List GatePacket := [(true, 0x1e00079e, 0x20820820, 0x98765432), (true, 0x1f0007df, 0x20820820, 0x98765431), (true, 0x1f7c07c0, 0x20820820, 0x98765421), (true, 0x1f7c001f, 0x20820820, 0x98765321)]

def restore_229 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_229.2.ws cell target lanes ticket

def childGroups_229 : List (List GatePacket) := [childPack_229_0, childPack_229_4, childPack_229_8, childPack_229_12, childPack_229_16, childPack_229_20, childPack_229_24, childPack_229_28, childPack_229_32]

def childReject_229 (ticket : GatePacket) : Bool :=
  let s := restore_229 ticket
  !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_229 : childGroups_229.flatten.map restore_229 = restart_229 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_229_0 : childPack_229_0.all childReject_229 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_229_4 : childPack_229_4.all childReject_229 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_229_8 : childPack_229_8.all childReject_229 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_229_12 : childPack_229_12.all childReject_229 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_229_16 : childPack_229_16.all childReject_229 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_229_20 : childPack_229_20.all childReject_229 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_229_24 : childPack_229_24.all childReject_229 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_229_28 : childPack_229_28.all childReject_229 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_229_32 : childPack_229_32.all childReject_229 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_229 : restart_229.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 c.1 c.2) = true := by
  rw [← child_frontier_229]
  have checks : childGroups_229.all (fun g => g.all childReject_229) = true := by
    simp only [childGroups_229, List.all_cons, List.all_nil, verified_childPack_229_0, verified_childPack_229_4, verified_childPack_229_8, verified_childPack_229_12, verified_childPack_229_16, verified_childPack_229_20, verified_childPack_229_24, verified_childPack_229_28, verified_childPack_229_32, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_229 : isGoalW target stalledParent_229.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_229 : batchCompute 10 (packetGroup_45.getD 4 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 7 stalledParent_229
    missedGoal_229 children_done_229

end PEqualNP.Lease125030FastLower.PlainOne
