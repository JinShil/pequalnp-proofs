import PlainOneSplitData
namespace PEqualNP.Lease125030FastLower.PlainOne
open PEqualNP.Lease125030FastLower

def childPack_218_0 : List GatePacket := [(false, 0x104007df, 0x20820820, 0x9876542), (false, 0x104007df, 0x20820820, 0x98765421), (false, 0x107c041f, 0x20820820, 0x9876532), (false, 0x107c041f, 0x20820820, 0x98765321)]
def childPack_218_4 : List GatePacket := [(false, 0x107c041f, 0x20820820, 0x98765324), (false, 0x1f40041f, 0x20820820, 0x9876432), (false, 0x1f40041f, 0x20820820, 0x98764321), (false, 0x1f00001f, 0x20820820, 0x98764312)]
def childPack_218_8 : List GatePacket := [(false, 0x1f00001f, 0x20820820, 0x98764315), (false, 0x1f040041, 0x20820820, 0x9874321), (false, 0x1f040041, 0x20820820, 0x98743215), (false, 0x1f080082, 0x20820820, 0x9864321)]
def childPack_218_12 : List GatePacket := [(false, 0x1f100104, 0x20820820, 0x9764321), (false, 0x1f200208, 0x20820820, 0x8764321), (false, 0x1f200208, 0x20820820, 0x87643215), (true, 0xf3c03c0, 0x20820820, 0x98765432)]
def childPack_218_16 : List GatePacket := [(true, 0x1f7c07c0, 0x20820820, 0x98765431), (true, 0x1f7c001f, 0x20820820, 0x98765421), (true, 0x1f0007df, 0x20820820, 0x98765321)]

def restore_218 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_218.2.ws cell target lanes ticket

def childGroups_218 : List (List GatePacket) := [childPack_218_0, childPack_218_4, childPack_218_8, childPack_218_12, childPack_218_16]

def childReject_218 (ticket : GatePacket) : Bool :=
  let s := restore_218 ticket
  !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_218 : childGroups_218.flatten.map restore_218 = restart_218 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_218_0 : childPack_218_0.all childReject_218 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_218_4 : childPack_218_4.all childReject_218 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_218_8 : childPack_218_8.all childReject_218 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_218_12 : childPack_218_12.all childReject_218 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_218_16 : childPack_218_16.all childReject_218 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_218 : restart_218.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 c.1 c.2) = true := by
  rw [← child_frontier_218]
  have checks : childGroups_218.all (fun g => g.all childReject_218) = true := by
    simp only [childGroups_218, List.all_cons, List.all_nil, verified_childPack_218_0, verified_childPack_218_4, verified_childPack_218_8, verified_childPack_218_12, verified_childPack_218_16, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_218 : isGoalW target stalledParent_218.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_218 : batchCompute 10 (packetGroup_43.getD 3 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 7 stalledParent_218
    missedGoal_218 children_done_218

end PEqualNP.Lease125030FastLower.PlainOne
