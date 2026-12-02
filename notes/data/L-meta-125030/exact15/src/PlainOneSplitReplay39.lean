import PlainOneSplitData
namespace PEqualNP.Lease125030FastLower.PlainOne
open PEqualNP.Lease125030FastLower

def childPack_39_0 : List GatePacket := [(false, 0x17c005f, 0x21820820, 0x7654321), (false, 0x17c07c1, 0x21820820, 0x765423), (false, 0x17c07c1, 0x21820820, 0x7654231), (false, 0x1f7c0041, 0x21820820, 0x765321)]
def childPack_39_4 : List GatePacket := [(false, 0x1f7c0041, 0x21820820, 0x7653241), (false, 0x37c00c3, 0x21820820, 0x764321), (false, 0x1f00001f, 0x21820820, 0x765312), (false, 0x1f00001f, 0x21820820, 0x765314)]
def childPack_39_8 : List GatePacket := [(false, 0x1f00001f, 0x21820820, 0x7653142), (false, 0x410011f, 0x21820820, 0x75431), (false, 0x410011f, 0x21820820, 0x754312), (false, 0x820021f, 0x21820820, 0x65431)]
def childPack_39_12 : List GatePacket := [(false, 0x820021f, 0x21820820, 0x654312), (false, 0x1f0007c0, 0x21820820, 0x765213), (false, 0x1f0007c0, 0x21820820, 0x765214), (false, 0x1f0007c0, 0x21820820, 0x7652143)]
def childPack_39_16 : List GatePacket := [(false, 0x82007c8, 0x21820820, 0x65421), (false, 0x82007c8, 0x21820820, 0x654213), (false, 0x1f080082, 0x21820820, 0x76321), (false, 0x1f080082, 0x21820820, 0x763214)]
def childPack_39_20 : List GatePacket := [(false, 0x1f100104, 0x21820820, 0x753214), (true, 0x1e00079e, 0x21820820, 0x765432), (true, 0x1e00079e, 0x21820820, 0x7654321), (true, 0x1f7c07c0, 0x21820820, 0x765431)]
def childPack_39_24 : List GatePacket := [(true, 0x1f7c07c0, 0x21820820, 0x7654312), (true, 0x1f7c001f, 0x21820820, 0x765421), (true, 0x1f7c001f, 0x21820820, 0x7654213)]

def restore_39 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_39.2.ws cell target lanes ticket

def childGroups_39 : List (List GatePacket) := [childPack_39_0, childPack_39_4, childPack_39_8, childPack_39_12, childPack_39_16, childPack_39_20, childPack_39_24]

def childReject_39 (ticket : GatePacket) : Bool :=
  let s := restore_39 ticket
  !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_39 : childGroups_39.flatten.map restore_39 = restart_39 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_39_0 : childPack_39_0.all childReject_39 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_39_4 : childPack_39_4.all childReject_39 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_39_8 : childPack_39_8.all childReject_39 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_39_12 : childPack_39_12.all childReject_39 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_39_16 : childPack_39_16.all childReject_39 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_39_20 : childPack_39_20.all childReject_39 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_39_24 : childPack_39_24.all childReject_39 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_39 : restart_39.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 c.1 c.2) = true := by
  rw [← child_frontier_39]
  have checks : childGroups_39.all (fun g => g.all childReject_39) = true := by
    simp only [childGroups_39, List.all_cons, List.all_nil, verified_childPack_39_0, verified_childPack_39_4, verified_childPack_39_8, verified_childPack_39_12, verified_childPack_39_16, verified_childPack_39_20, verified_childPack_39_24, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_39 : isGoalW target stalledParent_39.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_39 : batchCompute 10 (packetGroup_7.getD 4 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 7 stalledParent_39
    missedGoal_39 children_done_39

end PEqualNP.Lease125030FastLower.PlainOne
