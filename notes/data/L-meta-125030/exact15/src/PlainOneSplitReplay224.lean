import PlainOneSplitData
namespace PEqualNP.Lease125030FastLower.PlainOne
open PEqualNP.Lease125030FastLower

def childPack_224_0 : List GatePacket := [(false, 0x20807df, 0x20820820, 0x8765432), (false, 0x20807df, 0x20820820, 0x87654321), (false, 0x27c07c2, 0x20820820, 0x8765421), (false, 0x27c07c2, 0x20820820, 0x8765423)]
def childPack_224_4 : List GatePacket := [(false, 0x27c07c2, 0x20820820, 0x87654231), (false, 0x1f0807c2, 0x20820820, 0x8765324), (false, 0x1f0807c2, 0x20820820, 0x87653241), (false, 0x61807c6, 0x20820820, 0x8754321)]
def childPack_224_8 : List GatePacket := [(false, 0x1f00001f, 0x20820820, 0x8765312), (false, 0x1f00001f, 0x20820820, 0x8765314), (false, 0x1f00001f, 0x20820820, 0x87653142), (false, 0x410011f, 0x20820820, 0x8754312)]
def childPack_224_12 : List GatePacket := [(false, 0x820021f, 0x20820820, 0x865431), (false, 0x820021f, 0x20820820, 0x8654312), (false, 0x1040041f, 0x20820820, 0x765431), (false, 0x1040041f, 0x20820820, 0x7654312)]
def childPack_224_16 : List GatePacket := [(false, 0x1f7c0000, 0x20820820, 0x8765213), (false, 0x1f7c0000, 0x20820820, 0x8765214), (false, 0x1f7c0000, 0x20820820, 0x87652143), (false, 0x47c0104, 0x20820820, 0x875421)]
def childPack_224_20 : List GatePacket := [(false, 0x47c0104, 0x20820820, 0x8754213), (false, 0x87c0208, 0x20820820, 0x8654213), (false, 0x107c0410, 0x20820820, 0x7654213), (false, 0x1f040041, 0x20820820, 0x876321)]
def childPack_224_24 : List GatePacket := [(false, 0x1f040041, 0x20820820, 0x8763214), (false, 0x1f100104, 0x20820820, 0x8753214), (false, 0x1f200208, 0x20820820, 0x865321), (false, 0x1f200208, 0x20820820, 0x8653214)]
def childPack_224_28 : List GatePacket := [(false, 0x1f400410, 0x20820820, 0x765321), (false, 0x1f400410, 0x20820820, 0x7653214), (true, 0x1d74001d, 0x20820820, 0x8765432), (true, 0x1d74001d, 0x20820820, 0x87654321)]
def childPack_224_32 : List GatePacket := [(true, 0x1f7c07c0, 0x20820820, 0x8765431), (true, 0x1f7c07c0, 0x20820820, 0x87654312), (true, 0x1f0007df, 0x20820820, 0x8765421), (true, 0x1f0007df, 0x20820820, 0x87654213)]

def restore_224 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_224.2.ws cell target lanes ticket

def childGroups_224 : List (List GatePacket) := [childPack_224_0, childPack_224_4, childPack_224_8, childPack_224_12, childPack_224_16, childPack_224_20, childPack_224_24, childPack_224_28, childPack_224_32]

def childReject_224 (ticket : GatePacket) : Bool :=
  let s := restore_224 ticket
  !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_224 : childGroups_224.flatten.map restore_224 = restart_224 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_224_0 : childPack_224_0.all childReject_224 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_224_4 : childPack_224_4.all childReject_224 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_224_8 : childPack_224_8.all childReject_224 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_224_12 : childPack_224_12.all childReject_224 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_224_16 : childPack_224_16.all childReject_224 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_224_20 : childPack_224_20.all childReject_224 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_224_24 : childPack_224_24.all childReject_224 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_224_28 : childPack_224_28.all childReject_224 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_224_32 : childPack_224_32.all childReject_224 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_224 : restart_224.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 c.1 c.2) = true := by
  rw [← child_frontier_224]
  have checks : childGroups_224.all (fun g => g.all childReject_224) = true := by
    simp only [childGroups_224, List.all_cons, List.all_nil, verified_childPack_224_0, verified_childPack_224_4, verified_childPack_224_8, verified_childPack_224_12, verified_childPack_224_16, verified_childPack_224_20, verified_childPack_224_24, verified_childPack_224_28, verified_childPack_224_32, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_224 : isGoalW target stalledParent_224.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_224 : batchCompute 10 (packetGroup_44.getD 4 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 7 stalledParent_224
    missedGoal_224 children_done_224

end PEqualNP.Lease125030FastLower.PlainOne
