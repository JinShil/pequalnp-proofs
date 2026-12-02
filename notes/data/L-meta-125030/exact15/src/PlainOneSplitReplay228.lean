import PlainOneSplitData
namespace PEqualNP.Lease125030FastLower.PlainOne
open PEqualNP.Lease125030FastLower

def childPack_228_0 : List GatePacket := [(false, 0x17c005f, 0x20820820, 0x8765432), (false, 0x17c005f, 0x20820820, 0x87654321), (false, 0x17c07c1, 0x20820820, 0x8765423), (false, 0x17c07c1, 0x20820820, 0x87654231)]
def childPack_228_4 : List GatePacket := [(false, 0x1f7c0041, 0x20820820, 0x8765321), (false, 0x1f7c0041, 0x20820820, 0x8765324), (false, 0x1f7c0041, 0x20820820, 0x87653241), (false, 0x37c00c3, 0x20820820, 0x8764321)]
def childPack_228_8 : List GatePacket := [(false, 0x117c0451, 0x20820820, 0x7654321), (false, 0x1f00001f, 0x20820820, 0x8765312), (false, 0x1f00001f, 0x20820820, 0x8765314), (false, 0x1f00001f, 0x20820820, 0x87653142)]
def childPack_228_12 : List GatePacket := [(false, 0x208009f, 0x20820820, 0x8764312), (false, 0x410011f, 0x20820820, 0x875431), (false, 0x410011f, 0x20820820, 0x8754312), (false, 0x820021f, 0x20820820, 0x865431)]
def childPack_228_16 : List GatePacket := [(false, 0x820021f, 0x20820820, 0x8654312), (false, 0x1040041f, 0x20820820, 0x7654312), (false, 0x1f0007c0, 0x20820820, 0x8765213), (false, 0x1f0007c0, 0x20820820, 0x8765214)]
def childPack_228_20 : List GatePacket := [(false, 0x1f0007c0, 0x20820820, 0x87652143), (false, 0x20807c2, 0x20820820, 0x8764213), (false, 0x41007c4, 0x20820820, 0x875421), (false, 0x41007c4, 0x20820820, 0x8754213)]
def childPack_228_24 : List GatePacket := [(false, 0x82007c8, 0x20820820, 0x865421), (false, 0x82007c8, 0x20820820, 0x8654213), (false, 0x104007d0, 0x20820820, 0x7654213), (false, 0x1f080082, 0x20820820, 0x876321)]
def childPack_228_28 : List GatePacket := [(false, 0x1f080082, 0x20820820, 0x8763214), (false, 0x1f100104, 0x20820820, 0x8753214), (false, 0x1f200208, 0x20820820, 0x8653214), (false, 0x1f400410, 0x20820820, 0x765321)]
def childPack_228_32 : List GatePacket := [(false, 0x1f400410, 0x20820820, 0x7653214), (true, 0x1e00079e, 0x20820820, 0x8765432), (true, 0x1e00079e, 0x20820820, 0x87654321), (true, 0x1f7c07c0, 0x20820820, 0x8765431)]
def childPack_228_36 : List GatePacket := [(true, 0x1f7c07c0, 0x20820820, 0x87654312), (true, 0x1f7c001f, 0x20820820, 0x8765421), (true, 0x1f7c001f, 0x20820820, 0x87654213)]

def restore_228 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_228.2.ws cell target lanes ticket

def childGroups_228 : List (List GatePacket) := [childPack_228_0, childPack_228_4, childPack_228_8, childPack_228_12, childPack_228_16, childPack_228_20, childPack_228_24, childPack_228_28, childPack_228_32, childPack_228_36]

def childReject_228 (ticket : GatePacket) : Bool :=
  let s := restore_228 ticket
  !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_228 : childGroups_228.flatten.map restore_228 = restart_228 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_228_0 : childPack_228_0.all childReject_228 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_228_4 : childPack_228_4.all childReject_228 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_228_8 : childPack_228_8.all childReject_228 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_228_12 : childPack_228_12.all childReject_228 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_228_16 : childPack_228_16.all childReject_228 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_228_20 : childPack_228_20.all childReject_228 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_228_24 : childPack_228_24.all childReject_228 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_228_28 : childPack_228_28.all childReject_228 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_228_32 : childPack_228_32.all childReject_228 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_228_36 : childPack_228_36.all childReject_228 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_228 : restart_228.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 c.1 c.2) = true := by
  rw [← child_frontier_228]
  have checks : childGroups_228.all (fun g => g.all childReject_228) = true := by
    simp only [childGroups_228, List.all_cons, List.all_nil, verified_childPack_228_0, verified_childPack_228_4, verified_childPack_228_8, verified_childPack_228_12, verified_childPack_228_16, verified_childPack_228_20, verified_childPack_228_24, verified_childPack_228_28, verified_childPack_228_32, verified_childPack_228_36, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_228 : isGoalW target stalledParent_228.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_228 : batchCompute 10 (packetGroup_45.getD 3 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 7 stalledParent_228
    missedGoal_228 children_done_228

end PEqualNP.Lease125030FastLower.PlainOne
