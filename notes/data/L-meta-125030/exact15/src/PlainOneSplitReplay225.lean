import PlainOneSplitData
namespace PEqualNP.Lease125030FastLower.PlainOne
open PEqualNP.Lease125030FastLower

def childPack_225_0 : List GatePacket := [(false, 0x20807df, 0x20820820, 0x9876542), (false, 0x20807df, 0x20820820, 0x98765421), (false, 0x27c07c2, 0x20820820, 0x9876532), (false, 0x27c07c2, 0x20820820, 0x98765321)]
def childPack_225_4 : List GatePacket := [(false, 0x27c07c2, 0x20820820, 0x98765324), (false, 0x1f0807c2, 0x20820820, 0x9876432), (false, 0x1f0807c2, 0x20820820, 0x98764321), (false, 0x1f0007c0, 0x20820820, 0x98764312)]
def childPack_225_8 : List GatePacket := [(false, 0x1f0007c0, 0x20820820, 0x98764315), (false, 0x41007c4, 0x20820820, 0x9865431), (false, 0x41007c4, 0x20820820, 0x98654312), (false, 0x410011f, 0x20820820, 0x9865421)]
def childPack_225_12 : List GatePacket := [(false, 0x410011f, 0x20820820, 0x98654213), (false, 0x820021f, 0x20820820, 0x9765421), (false, 0x820021f, 0x20820820, 0x97654213), (false, 0x1040041f, 0x20820820, 0x8765421)]
def childPack_225_16 : List GatePacket := [(false, 0x1040041f, 0x20820820, 0x87654213), (false, 0x47c0104, 0x20820820, 0x9865321), (false, 0x87c0208, 0x20820820, 0x9765321), (false, 0x107c0410, 0x20820820, 0x8765321)]
def childPack_225_20 : List GatePacket := [(false, 0x107c0410, 0x20820820, 0x87653214), (false, 0x1f040041, 0x20820820, 0x9874321), (false, 0x1f040041, 0x20820820, 0x98743215), (false, 0x1f100104, 0x20820820, 0x9864321)]
def childPack_225_24 : List GatePacket := [(false, 0x1f200208, 0x20820820, 0x9764321), (false, 0x1f200208, 0x20820820, 0x97643215), (false, 0x1f400410, 0x20820820, 0x8764321), (true, 0x1d74001d, 0x20820820, 0x98765432)]
def childPack_225_28 : List GatePacket := [(true, 0x1f7c001f, 0x20820820, 0x98765431), (true, 0x1f7c07c0, 0x20820820, 0x98765421), (true, 0x1f0007df, 0x20820820, 0x98765321)]

def restore_225 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_225.2.ws cell target lanes ticket

def childGroups_225 : List (List GatePacket) := [childPack_225_0, childPack_225_4, childPack_225_8, childPack_225_12, childPack_225_16, childPack_225_20, childPack_225_24, childPack_225_28]

def childReject_225 (ticket : GatePacket) : Bool :=
  let s := restore_225 ticket
  !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_225 : childGroups_225.flatten.map restore_225 = restart_225 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_225_0 : childPack_225_0.all childReject_225 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_225_4 : childPack_225_4.all childReject_225 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_225_8 : childPack_225_8.all childReject_225 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_225_12 : childPack_225_12.all childReject_225 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_225_16 : childPack_225_16.all childReject_225 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_225_20 : childPack_225_20.all childReject_225 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_225_24 : childPack_225_24.all childReject_225 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_225_28 : childPack_225_28.all childReject_225 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_225 : restart_225.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 c.1 c.2) = true := by
  rw [← child_frontier_225]
  have checks : childGroups_225.all (fun g => g.all childReject_225) = true := by
    simp only [childGroups_225, List.all_cons, List.all_nil, verified_childPack_225_0, verified_childPack_225_4, verified_childPack_225_8, verified_childPack_225_12, verified_childPack_225_16, verified_childPack_225_20, verified_childPack_225_24, verified_childPack_225_28, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_225 : isGoalW target stalledParent_225.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_225 : batchCompute 10 (packetGroup_45.getD 0 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 7 stalledParent_225
    missedGoal_225 children_done_225

end PEqualNP.Lease125030FastLower.PlainOne
