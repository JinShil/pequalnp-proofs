import PlainOneSplitData
namespace PEqualNP.Lease125030FastLower.PlainOne
open PEqualNP.Lease125030FastLower

def childPack_216_0 : List GatePacket := [(false, 0x10407df, 0x20820820, 0x9876542), (false, 0x10407df, 0x20820820, 0x98765421), (false, 0x10407df, 0x20820820, 0x98765423), (false, 0x10407df, 0x20820820, 0x987654231)]
def childPack_216_4 : List GatePacket := [(false, 0x17c005f, 0x20820820, 0x9876532), (false, 0x17c005f, 0x20820820, 0x98765321), (false, 0x17c005f, 0x20820820, 0x987653241), (false, 0x1f04005f, 0x20820820, 0x9876432)]
def childPack_216_8 : List GatePacket := [(false, 0x1f04005f, 0x20820820, 0x98764321), (false, 0x1f04005f, 0x20820820, 0x987643251), (false, 0x1f00001f, 0x20820820, 0x98764312), (false, 0x1f00001f, 0x20820820, 0x98764315)]
def childPack_216_12 : List GatePacket := [(false, 0x1f00001f, 0x20820820, 0x987643152), (false, 0x208009f, 0x20820820, 0x9875431), (false, 0x208009f, 0x20820820, 0x98754312), (false, 0x1f0007c0, 0x20820820, 0x987642153)]
def childPack_216_16 : List GatePacket := [(false, 0x20807c2, 0x20820820, 0x9875421), (false, 0x41007c4, 0x20820820, 0x9865421), (false, 0x82007c8, 0x20820820, 0x9765421), (false, 0x82007c8, 0x20820820, 0x97654213)]
def childPack_216_20 : List GatePacket := [(false, 0x104007d0, 0x20820820, 0x8765421), (false, 0x104007d0, 0x20820820, 0x87654213), (false, 0x1f7c0000, 0x20820820, 0x987632154), (false, 0x27c0082, 0x20820820, 0x9875321)]
def childPack_216_24 : List GatePacket := [(false, 0x47c0104, 0x20820820, 0x9865321), (false, 0x47c0104, 0x20820820, 0x98653214), (false, 0x87c0208, 0x20820820, 0x9765321), (false, 0x87c0208, 0x20820820, 0x97653214)]
def childPack_216_28 : List GatePacket := [(false, 0x107c0410, 0x20820820, 0x8765321), (false, 0x1f080082, 0x20820820, 0x9874321), (false, 0x1f080082, 0x20820820, 0x98743215), (false, 0x1f100104, 0x20820820, 0x9864321)]
def childPack_216_32 : List GatePacket := [(false, 0x1f100104, 0x20820820, 0x98643215), (false, 0x1f200208, 0x20820820, 0x9764321), (false, 0x1f400410, 0x20820820, 0x8764321), (false, 0x1f400410, 0x20820820, 0x87643215)]
def childPack_216_36 : List GatePacket := [(true, 0x1e780780, 0x20820820, 0x98765432), (true, 0x1e780780, 0x20820820, 0x987654321), (true, 0x1f7c07c0, 0x20820820, 0x98765431), (true, 0x1f7c07c0, 0x20820820, 0x987654312)]
def childPack_216_40 : List GatePacket := [(true, 0x1f7c001f, 0x20820820, 0x98765421), (true, 0x1f7c001f, 0x20820820, 0x987654213), (true, 0x1f0007df, 0x20820820, 0x98765321), (true, 0x1f0007df, 0x20820820, 0x987653214)]

def restore_216 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_216.2.ws cell target lanes ticket

def childGroups_216 : List (List GatePacket) := [childPack_216_0, childPack_216_4, childPack_216_8, childPack_216_12, childPack_216_16, childPack_216_20, childPack_216_24, childPack_216_28, childPack_216_32, childPack_216_36, childPack_216_40]

def childReject_216 (ticket : GatePacket) : Bool :=
  let s := restore_216 ticket
  !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_216 : childGroups_216.flatten.map restore_216 = restart_216 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_216_0 : childPack_216_0.all childReject_216 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_216_4 : childPack_216_4.all childReject_216 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_216_8 : childPack_216_8.all childReject_216 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_216_12 : childPack_216_12.all childReject_216 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_216_16 : childPack_216_16.all childReject_216 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_216_20 : childPack_216_20.all childReject_216 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_216_24 : childPack_216_24.all childReject_216 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_216_28 : childPack_216_28.all childReject_216 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_216_32 : childPack_216_32.all childReject_216 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_216_36 : childPack_216_36.all childReject_216 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_216_40 : childPack_216_40.all childReject_216 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_216 : restart_216.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 c.1 c.2) = true := by
  rw [← child_frontier_216]
  have checks : childGroups_216.all (fun g => g.all childReject_216) = true := by
    simp only [childGroups_216, List.all_cons, List.all_nil, verified_childPack_216_0, verified_childPack_216_4, verified_childPack_216_8, verified_childPack_216_12, verified_childPack_216_16, verified_childPack_216_20, verified_childPack_216_24, verified_childPack_216_28, verified_childPack_216_32, verified_childPack_216_36, verified_childPack_216_40, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_216 : isGoalW target stalledParent_216.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_216 : batchCompute 10 (packetGroup_43.getD 1 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 7 stalledParent_216
    missedGoal_216 children_done_216

end PEqualNP.Lease125030FastLower.PlainOne
