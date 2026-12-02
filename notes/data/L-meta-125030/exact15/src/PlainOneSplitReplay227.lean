import PlainOneSplitData
namespace PEqualNP.Lease125030FastLower.PlainOne
open PEqualNP.Lease125030FastLower

def childPack_227_0 : List GatePacket := [(false, 0x104007df, 0x20820820, 0x9876542), (false, 0x104007df, 0x20820820, 0x98765421), (false, 0x104007df, 0x20820820, 0x987654231), (false, 0x107c07d0, 0x20820820, 0x9876532)]
def childPack_227_4 : List GatePacket := [(false, 0x107c07d0, 0x20820820, 0x98765321), (false, 0x107c07d0, 0x20820820, 0x987653241), (false, 0x1f4007d0, 0x20820820, 0x9876432), (false, 0x1f4007d0, 0x20820820, 0x98764321)]
def childPack_227_8 : List GatePacket := [(false, 0x1f4007d0, 0x20820820, 0x98764325), (false, 0x1f4007d0, 0x20820820, 0x987643251), (false, 0x1f0007c0, 0x20820820, 0x9876431), (false, 0x1f0007c0, 0x20820820, 0x98764312)]
def childPack_227_12 : List GatePacket := [(false, 0x1f0007c0, 0x20820820, 0x98764315), (false, 0x1f0007c0, 0x20820820, 0x987643152), (false, 0x1f00001f, 0x20820820, 0x987642153), (false, 0x1f7c0000, 0x20820820, 0x987632154)]
def childPack_227_16 : List GatePacket := [(false, 0x1f040041, 0x20820820, 0x9874321), (false, 0x1f080082, 0x20820820, 0x9864321), (false, 0x1f080082, 0x20820820, 0x98643215), (false, 0x1f100104, 0x20820820, 0x9764321)]
def childPack_227_20 : List GatePacket := [(false, 0x1f100104, 0x20820820, 0x97643215), (false, 0x1f200208, 0x20820820, 0x8764321), (true, 0xf3c000f, 0x20820820, 0x98765432), (true, 0xf3c000f, 0x20820820, 0x987654321)]
def childPack_227_24 : List GatePacket := [(true, 0x1f7c001f, 0x20820820, 0x98765431), (true, 0x1f7c001f, 0x20820820, 0x987654312), (true, 0x1f7c07c0, 0x20820820, 0x98765421), (true, 0x1f7c07c0, 0x20820820, 0x987654213)]
def childPack_227_28 : List GatePacket := [(true, 0x1f0007df, 0x20820820, 0x98765321), (true, 0x1f0007df, 0x20820820, 0x987653214)]

def restore_227 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_227.2.ws cell target lanes ticket

def childGroups_227 : List (List GatePacket) := [childPack_227_0, childPack_227_4, childPack_227_8, childPack_227_12, childPack_227_16, childPack_227_20, childPack_227_24, childPack_227_28]

def childReject_227 (ticket : GatePacket) : Bool :=
  let s := restore_227 ticket
  !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_227 : childGroups_227.flatten.map restore_227 = restart_227 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_227_0 : childPack_227_0.all childReject_227 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_227_4 : childPack_227_4.all childReject_227 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_227_8 : childPack_227_8.all childReject_227 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_227_12 : childPack_227_12.all childReject_227 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_227_16 : childPack_227_16.all childReject_227 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_227_20 : childPack_227_20.all childReject_227 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_227_24 : childPack_227_24.all childReject_227 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_227_28 : childPack_227_28.all childReject_227 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_227 : restart_227.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 c.1 c.2) = true := by
  rw [← child_frontier_227]
  have checks : childGroups_227.all (fun g => g.all childReject_227) = true := by
    simp only [childGroups_227, List.all_cons, List.all_nil, verified_childPack_227_0, verified_childPack_227_4, verified_childPack_227_8, verified_childPack_227_12, verified_childPack_227_16, verified_childPack_227_20, verified_childPack_227_24, verified_childPack_227_28, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_227 : isGoalW target stalledParent_227.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_227 : batchCompute 10 (packetGroup_45.getD 2 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 7 stalledParent_227
    missedGoal_227 children_done_227

end PEqualNP.Lease125030FastLower.PlainOne
