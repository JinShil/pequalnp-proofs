import PlainOneSplitData
namespace PEqualNP.Lease125030FastLower.PlainOne
open PEqualNP.Lease125030FastLower

def childPack_226_0 : List GatePacket := [(false, 0x104007df, 0x20820820, 0x8765432), (false, 0x104007df, 0x20820820, 0x87654321), (false, 0x107c07d0, 0x20820820, 0x8765423), (false, 0x107c07d0, 0x20820820, 0x87654231)]
def childPack_226_4 : List GatePacket := [(false, 0x1f4007d0, 0x20820820, 0x8765321), (false, 0x1f4007d0, 0x20820820, 0x8765324), (false, 0x1f4007d0, 0x20820820, 0x87653241), (false, 0x114407d1, 0x20820820, 0x8764321)]
def childPack_226_8 : List GatePacket := [(false, 0x186007d8, 0x20820820, 0x7654321), (false, 0x1f00001f, 0x20820820, 0x8765312), (false, 0x1f00001f, 0x20820820, 0x8765314), (false, 0x1f00001f, 0x20820820, 0x87653142)]
def childPack_226_12 : List GatePacket := [(false, 0x1f7c0000, 0x20820820, 0x8765213), (false, 0x1f7c0000, 0x20820820, 0x8765214), (false, 0x1f7c0000, 0x20820820, 0x87652143), (false, 0x1f040041, 0x20820820, 0x876321)]
def childPack_226_16 : List GatePacket := [(false, 0x1f040041, 0x20820820, 0x8763214), (false, 0x1f080082, 0x20820820, 0x8753214), (false, 0x1f100104, 0x20820820, 0x8653214), (false, 0x1f200208, 0x20820820, 0x765321)]
def childPack_226_20 : List GatePacket := [(false, 0x1f200208, 0x20820820, 0x7653214), (true, 0xf3c000f, 0x20820820, 0x8765432), (true, 0xf3c000f, 0x20820820, 0x87654321), (true, 0x1f7c07c0, 0x20820820, 0x8765431)]
def childPack_226_24 : List GatePacket := [(true, 0x1f7c07c0, 0x20820820, 0x87654312), (true, 0x1f0007df, 0x20820820, 0x8765421), (true, 0x1f0007df, 0x20820820, 0x87654213)]

def restore_226 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_226.2.ws cell target lanes ticket

def childGroups_226 : List (List GatePacket) := [childPack_226_0, childPack_226_4, childPack_226_8, childPack_226_12, childPack_226_16, childPack_226_20, childPack_226_24]

def childReject_226 (ticket : GatePacket) : Bool :=
  let s := restore_226 ticket
  !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_226 : childGroups_226.flatten.map restore_226 = restart_226 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_226_0 : childPack_226_0.all childReject_226 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_226_4 : childPack_226_4.all childReject_226 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_226_8 : childPack_226_8.all childReject_226 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_226_12 : childPack_226_12.all childReject_226 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_226_16 : childPack_226_16.all childReject_226 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_226_20 : childPack_226_20.all childReject_226 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_226_24 : childPack_226_24.all childReject_226 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_226 : restart_226.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 c.1 c.2) = true := by
  rw [← child_frontier_226]
  have checks : childGroups_226.all (fun g => g.all childReject_226) = true := by
    simp only [childGroups_226, List.all_cons, List.all_nil, verified_childPack_226_0, verified_childPack_226_4, verified_childPack_226_8, verified_childPack_226_12, verified_childPack_226_16, verified_childPack_226_20, verified_childPack_226_24, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_226 : isGoalW target stalledParent_226.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_226 : batchCompute 10 (packetGroup_45.getD 1 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 7 stalledParent_226
    missedGoal_226 children_done_226

end PEqualNP.Lease125030FastLower.PlainOne
