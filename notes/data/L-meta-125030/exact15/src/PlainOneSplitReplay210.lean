import PlainOneSplitData
namespace PEqualNP.Lease125030FastLower.PlainOne
open PEqualNP.Lease125030FastLower

def childPack_210_0 : List GatePacket := [(false, 0x10407df, 0x20820820, 0x9876432), (false, 0x20807df, 0x20820820, 0x9875432), (false, 0x41007df, 0x20820820, 0x9865432), (false, 0x82007df, 0x20820820, 0x9765432)]
def childPack_210_4 : List GatePacket := [(false, 0x104007df, 0x20820820, 0x8765432), (false, 0x7c07c0, 0x20820820, 0x9876541), (false, 0x7c07c0, 0x20820820, 0x98765412), (false, 0x1f0007c0, 0x20820820, 0x9876531)]
def childPack_210_8 : List GatePacket := [(false, 0x1f0007c0, 0x20820820, 0x98765312), (false, 0x10407c1, 0x20820820, 0x9876431), (false, 0x10407c1, 0x20820820, 0x98764312), (false, 0x20807c2, 0x20820820, 0x98754312)]
def childPack_210_12 : List GatePacket := [(false, 0x41007c4, 0x20820820, 0x9865431), (false, 0x41007c4, 0x20820820, 0x98654312), (false, 0x82007c8, 0x20820820, 0x97654312), (false, 0x104007d0, 0x20820820, 0x87654312)]
def childPack_210_16 : List GatePacket := [(false, 0x17c0041, 0x20820820, 0x9876421), (false, 0x27c0082, 0x20820820, 0x9875421), (false, 0x47c0104, 0x20820820, 0x9865421), (false, 0x87c0208, 0x20820820, 0x9765421)]
def childPack_210_20 : List GatePacket := [(false, 0x107c0410, 0x20820820, 0x8765421), (false, 0x1f040041, 0x20820820, 0x9876321), (false, 0x1f080082, 0x20820820, 0x9875321), (false, 0x1f100104, 0x20820820, 0x9865321)]
def childPack_210_24 : List GatePacket := [(false, 0x1f200208, 0x20820820, 0x9765321), (false, 0x1f400410, 0x20820820, 0x8765321), (true, 0x1f7c001f, 0x20820820, 0x987654312)]

def restore_210 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_210.2.ws cell target lanes ticket

def childGroups_210 : List (List GatePacket) := [childPack_210_0, childPack_210_4, childPack_210_8, childPack_210_12, childPack_210_16, childPack_210_20, childPack_210_24]

def childReject_210 (ticket : GatePacket) : Bool :=
  let s := restore_210 ticket
  !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_210 : childGroups_210.flatten.map restore_210 = restart_210 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_210_0 : childPack_210_0.all childReject_210 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_210_4 : childPack_210_4.all childReject_210 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_210_8 : childPack_210_8.all childReject_210 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_210_12 : childPack_210_12.all childReject_210 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_210_16 : childPack_210_16.all childReject_210 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_210_20 : childPack_210_20.all childReject_210 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_210_24 : childPack_210_24.all childReject_210 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_210 : restart_210.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 c.1 c.2) = true := by
  rw [← child_frontier_210]
  have checks : childGroups_210.all (fun g => g.all childReject_210) = true := by
    simp only [childGroups_210, List.all_cons, List.all_nil, verified_childPack_210_0, verified_childPack_210_4, verified_childPack_210_8, verified_childPack_210_12, verified_childPack_210_16, verified_childPack_210_20, verified_childPack_210_24, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_210 : isGoalW target stalledParent_210.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_210 : batchCompute 10 (packetGroup_42.getD 0 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 7 stalledParent_210
    missedGoal_210 children_done_210

end PEqualNP.Lease125030FastLower.PlainOne
