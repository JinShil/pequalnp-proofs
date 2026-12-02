import PlainOneSplitData
namespace PEqualNP.Lease125030FastLower.PlainOne
open PEqualNP.Lease125030FastLower

def childPack_221_0 : List GatePacket := [(false, 0x1f0007df, 0x20820820, 0xa98765324), (false, 0x1f7c07c0, 0x20820820, 0xa98764325), (false, 0x1f4007d0, 0x20820820, 0x98765432), (false, 0x1f4007d0, 0x20820820, 0x987654321)]
def childPack_221_4 : List GatePacket := [(false, 0x1f7c0000, 0x20820820, 0xa98764215), (false, 0x1f040041, 0x20820820, 0xa9875421), (false, 0x1f080082, 0x20820820, 0xa9865421), (false, 0x1f080082, 0x20820820, 0xa98654213)]
def childPack_221_8 : List GatePacket := [(false, 0x1f100104, 0x20820820, 0xa9765421), (false, 0x1f100104, 0x20820820, 0xa97654213), (false, 0x1f200208, 0x20820820, 0xa8765421), (false, 0x1f400410, 0x20820820, 0x98765421)]
def childPack_221_12 : List GatePacket := [(false, 0x1f400410, 0x20820820, 0x987654213), (true, 0x7c001f, 0x20820820, 0xa98765432)]

def restore_221 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_221.2.ws cell target lanes ticket

def childGroups_221 : List (List GatePacket) := [childPack_221_0, childPack_221_4, childPack_221_8, childPack_221_12]

def childReject_221 (ticket : GatePacket) : Bool :=
  let s := restore_221 ticket
  !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_221 : childGroups_221.flatten.map restore_221 = restart_221 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_221_0 : childPack_221_0.all childReject_221 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_221_4 : childPack_221_4.all childReject_221 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_221_8 : childPack_221_8.all childReject_221 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_221_12 : childPack_221_12.all childReject_221 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_221 : restart_221.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 c.1 c.2) = true := by
  rw [← child_frontier_221]
  have checks : childGroups_221.all (fun g => g.all childReject_221) = true := by
    simp only [childGroups_221, List.all_cons, List.all_nil, verified_childPack_221_0, verified_childPack_221_4, verified_childPack_221_8, verified_childPack_221_12, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_221 : isGoalW target stalledParent_221.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_221 : batchCompute 10 (packetGroup_44.getD 1 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 7 stalledParent_221
    missedGoal_221 children_done_221

end PEqualNP.Lease125030FastLower.PlainOne
