import PlainOneSplitData
namespace PEqualNP.Lease125030FastLower.PlainOne
open PEqualNP.Lease125030FastLower

def childPack_214_0 : List GatePacket := [(false, 0x7c07df, 0x20820820, 0xa98765324), (false, 0x1f7c001f, 0x20820820, 0xa98764325), (false, 0x107c041f, 0x20820820, 0x98765432), (false, 0x1f00001f, 0x20820820, 0xa98764315)]
def childPack_214_4 : List GatePacket := [(false, 0x104005f, 0x20820820, 0xa9875431), (false, 0x104005f, 0x20820820, 0xa98754312), (false, 0x208009f, 0x20820820, 0xa9865431), (false, 0x208009f, 0x20820820, 0xa98654312)]
def childPack_214_8 : List GatePacket := [(false, 0x410011f, 0x20820820, 0xa9765431), (false, 0x820021f, 0x20820820, 0xa8765431), (false, 0x1040041f, 0x20820820, 0x98765431), (false, 0x7c07c0, 0x20820820, 0xa98765214)]
def childPack_214_12 : List GatePacket := [(false, 0x1f7c0000, 0x20820820, 0xa98764215), (false, 0x17c0041, 0x20820820, 0xa9875421), (false, 0x27c0082, 0x20820820, 0xa9865421), (false, 0x47c0104, 0x20820820, 0xa9765421)]
def childPack_214_16 : List GatePacket := [(false, 0x47c0104, 0x20820820, 0xa97654213), (false, 0x87c0208, 0x20820820, 0xa8765421), (false, 0x87c0208, 0x20820820, 0xa87654213), (false, 0x107c0410, 0x20820820, 0x98765421)]
def childPack_214_20 : List GatePacket := [(false, 0x10407c1, 0x20820820, 0xa9875321), (false, 0x10407c1, 0x20820820, 0xa98753214), (false, 0x20807c2, 0x20820820, 0xa9865321), (false, 0x41007c4, 0x20820820, 0xa9765321)]
def childPack_214_24 : List GatePacket := [(false, 0x82007c8, 0x20820820, 0xa8765321), (false, 0x82007c8, 0x20820820, 0xa87653214), (false, 0x104007d0, 0x20820820, 0x98765321), (false, 0x104007d0, 0x20820820, 0x987653214)]
def childPack_214_28 : List GatePacket := [(false, 0x1f040041, 0x20820820, 0xa9874321), (false, 0x1f080082, 0x20820820, 0xa9864321), (false, 0x1f080082, 0x20820820, 0xa98643215), (false, 0x1f100104, 0x20820820, 0xa9764321)]
def childPack_214_32 : List GatePacket := [(false, 0x1f100104, 0x20820820, 0xa97643215), (false, 0x1f200208, 0x20820820, 0xa8764321), (false, 0x1f400410, 0x20820820, 0x98764321), (false, 0x1f400410, 0x20820820, 0x987643215)]
def childPack_214_36 : List GatePacket := [(true, 0x1f0007c0, 0x20820820, 0xa98765432)]

def restore_214 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_214.2.ws cell target lanes ticket

def childGroups_214 : List (List GatePacket) := [childPack_214_0, childPack_214_4, childPack_214_8, childPack_214_12, childPack_214_16, childPack_214_20, childPack_214_24, childPack_214_28, childPack_214_32, childPack_214_36]

def childReject_214 (ticket : GatePacket) : Bool :=
  let s := restore_214 ticket
  !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_214 : childGroups_214.flatten.map restore_214 = restart_214 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_214_0 : childPack_214_0.all childReject_214 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_214_4 : childPack_214_4.all childReject_214 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_214_8 : childPack_214_8.all childReject_214 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_214_12 : childPack_214_12.all childReject_214 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_214_16 : childPack_214_16.all childReject_214 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_214_20 : childPack_214_20.all childReject_214 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_214_24 : childPack_214_24.all childReject_214 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_214_28 : childPack_214_28.all childReject_214 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_214_32 : childPack_214_32.all childReject_214 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_214_36 : childPack_214_36.all childReject_214 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_214 : restart_214.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 c.1 c.2) = true := by
  rw [← child_frontier_214]
  have checks : childGroups_214.all (fun g => g.all childReject_214) = true := by
    simp only [childGroups_214, List.all_cons, List.all_nil, verified_childPack_214_0, verified_childPack_214_4, verified_childPack_214_8, verified_childPack_214_12, verified_childPack_214_16, verified_childPack_214_20, verified_childPack_214_24, verified_childPack_214_28, verified_childPack_214_32, verified_childPack_214_36, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_214 : isGoalW target stalledParent_214.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_214 : batchCompute 10 (packetGroup_42.getD 4 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 7 stalledParent_214
    missedGoal_214 children_done_214

end PEqualNP.Lease125030FastLower.PlainOne
