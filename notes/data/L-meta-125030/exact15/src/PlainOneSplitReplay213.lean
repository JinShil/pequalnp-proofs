import PlainOneSplitData
namespace PEqualNP.Lease125030FastLower.PlainOne
open PEqualNP.Lease125030FastLower

def childPack_213_0 : List GatePacket := [(false, 0x17c005f, 0x20820820, 0x9876432), (false, 0x27c009f, 0x20820820, 0x9875432), (false, 0x47c011f, 0x20820820, 0x9865432), (false, 0x87c021f, 0x20820820, 0x9765432)]
def childPack_213_4 : List GatePacket := [(false, 0x107c041f, 0x20820820, 0x8765432), (false, 0x7c07c0, 0x20820820, 0x9876541), (false, 0x7c07c0, 0x20820820, 0x98765412), (false, 0x1f7c0000, 0x20820820, 0x9876531)]
def childPack_213_8 : List GatePacket := [(false, 0x1f7c0000, 0x20820820, 0x98765312), (false, 0x17c0041, 0x20820820, 0x98764312), (false, 0x27c0082, 0x20820820, 0x98754312), (false, 0x47c0104, 0x20820820, 0x98654312)]
def childPack_213_12 : List GatePacket := [(false, 0x87c0208, 0x20820820, 0x97654312), (false, 0x107c0410, 0x20820820, 0x8765431), (false, 0x107c0410, 0x20820820, 0x87654312), (false, 0x10407c1, 0x20820820, 0x9876421)]
def childPack_213_16 : List GatePacket := [(false, 0x20807c2, 0x20820820, 0x9875421), (false, 0x41007c4, 0x20820820, 0x9865421), (false, 0x82007c8, 0x20820820, 0x9765421), (false, 0x104007d0, 0x20820820, 0x8765421)]
def childPack_213_20 : List GatePacket := [(false, 0x1f040041, 0x20820820, 0x9876321), (false, 0x1f080082, 0x20820820, 0x9875321), (false, 0x1f100104, 0x20820820, 0x9865321), (false, 0x1f200208, 0x20820820, 0x9765321)]
def childPack_213_24 : List GatePacket := [(false, 0x1f400410, 0x20820820, 0x8765321), (true, 0x1f0007df, 0x20820820, 0x987654312)]

def restore_213 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_213.2.ws cell target lanes ticket

def childGroups_213 : List (List GatePacket) := [childPack_213_0, childPack_213_4, childPack_213_8, childPack_213_12, childPack_213_16, childPack_213_20, childPack_213_24]

def childReject_213 (ticket : GatePacket) : Bool :=
  let s := restore_213 ticket
  !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_213 : childGroups_213.flatten.map restore_213 = restart_213 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_213_0 : childPack_213_0.all childReject_213 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_213_4 : childPack_213_4.all childReject_213 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_213_8 : childPack_213_8.all childReject_213 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_213_12 : childPack_213_12.all childReject_213 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_213_16 : childPack_213_16.all childReject_213 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_213_20 : childPack_213_20.all childReject_213 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_213_24 : childPack_213_24.all childReject_213 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_213 : restart_213.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 c.1 c.2) = true := by
  rw [← child_frontier_213]
  have checks : childGroups_213.all (fun g => g.all childReject_213) = true := by
    simp only [childGroups_213, List.all_cons, List.all_nil, verified_childPack_213_0, verified_childPack_213_4, verified_childPack_213_8, verified_childPack_213_12, verified_childPack_213_16, verified_childPack_213_20, verified_childPack_213_24, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_213 : isGoalW target stalledParent_213.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_213 : batchCompute 10 (packetGroup_42.getD 3 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 7 stalledParent_213
    missedGoal_213 children_done_213

end PEqualNP.Lease125030FastLower.PlainOne
