import PlainOneSplitData
namespace PEqualNP.Lease125030FastLower.PlainOne
open PEqualNP.Lease125030FastLower

def childPack_212_0 : List GatePacket := [(false, 0x17c005f, 0x20820820, 0x9876432), (false, 0x27c009f, 0x20820820, 0x9875432), (false, 0x47c011f, 0x20820820, 0x9865432), (false, 0x87c021f, 0x20820820, 0x9765432)]
def childPack_212_4 : List GatePacket := [(false, 0x107c041f, 0x20820820, 0x8765432), (false, 0x1f00001f, 0x20820820, 0x9876531), (false, 0x1f00001f, 0x20820820, 0x98765312), (false, 0x104005f, 0x20820820, 0x98764312)]
def childPack_212_8 : List GatePacket := [(false, 0x208009f, 0x20820820, 0x98754312), (false, 0x410011f, 0x20820820, 0x98654312), (false, 0x820021f, 0x20820820, 0x97654312), (false, 0x1040041f, 0x20820820, 0x8765431)]
def childPack_212_12 : List GatePacket := [(false, 0x1040041f, 0x20820820, 0x87654312), (false, 0x10407c1, 0x20820820, 0x9876421), (false, 0x20807c2, 0x20820820, 0x9875421), (false, 0x41007c4, 0x20820820, 0x9865421)]
def childPack_212_16 : List GatePacket := [(false, 0x82007c8, 0x20820820, 0x9765421), (false, 0x104007d0, 0x20820820, 0x8765421), (false, 0x1f040041, 0x20820820, 0x9876321), (false, 0x1f080082, 0x20820820, 0x9875321)]
def childPack_212_20 : List GatePacket := [(false, 0x1f100104, 0x20820820, 0x9865321), (false, 0x1f200208, 0x20820820, 0x9765321), (false, 0x1f400410, 0x20820820, 0x8765321), (true, 0x1f7c07c0, 0x20820820, 0x987654312)]

def restore_212 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_212.2.ws cell target lanes ticket

def childGroups_212 : List (List GatePacket) := [childPack_212_0, childPack_212_4, childPack_212_8, childPack_212_12, childPack_212_16, childPack_212_20]

def childReject_212 (ticket : GatePacket) : Bool :=
  let s := restore_212 ticket
  !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_212 : childGroups_212.flatten.map restore_212 = restart_212 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_212_0 : childPack_212_0.all childReject_212 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_212_4 : childPack_212_4.all childReject_212 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_212_8 : childPack_212_8.all childReject_212 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_212_12 : childPack_212_12.all childReject_212 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_212_16 : childPack_212_16.all childReject_212 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_212_20 : childPack_212_20.all childReject_212 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_212 : restart_212.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 c.1 c.2) = true := by
  rw [← child_frontier_212]
  have checks : childGroups_212.all (fun g => g.all childReject_212) = true := by
    simp only [childGroups_212, List.all_cons, List.all_nil, verified_childPack_212_0, verified_childPack_212_4, verified_childPack_212_8, verified_childPack_212_12, verified_childPack_212_16, verified_childPack_212_20, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_212 : isGoalW target stalledParent_212.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_212 : batchCompute 10 (packetGroup_42.getD 2 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 7 stalledParent_212
    missedGoal_212 children_done_212

end PEqualNP.Lease125030FastLower.PlainOne
