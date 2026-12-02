import PlainOneSplitData
namespace PEqualNP.Lease125030FastLower.PlainOne
open PEqualNP.Lease125030FastLower

def childPack_37_0 : List GatePacket := [(false, 0x10407df, 0x21820820, 0x765431), (false, 0x10407df, 0x21820820, 0x7654321), (false, 0x17c07c1, 0x21820820, 0x765423), (false, 0x17c07c1, 0x21820820, 0x7654231)]
def childPack_37_4 : List GatePacket := [(false, 0x1f0407c1, 0x21820820, 0x7653241), (false, 0x92407c9, 0x21820820, 0x654321), (false, 0x1f00001f, 0x21820820, 0x765312), (false, 0x1f00001f, 0x21820820, 0x765314)]
def childPack_37_8 : List GatePacket := [(false, 0x1f00001f, 0x21820820, 0x7653142), (false, 0x410011f, 0x21820820, 0x754312), (false, 0x820021f, 0x21820820, 0x65431), (false, 0x820021f, 0x21820820, 0x654312)]
def childPack_37_12 : List GatePacket := [(false, 0x1f7c0000, 0x21820820, 0x765213), (false, 0x1f7c0000, 0x21820820, 0x765214), (false, 0x1f7c0000, 0x21820820, 0x7652143), (false, 0x27c0082, 0x21820820, 0x76421)]
def childPack_37_16 : List GatePacket := [(false, 0x27c0082, 0x21820820, 0x764213), (false, 0x1f080082, 0x21820820, 0x76321), (false, 0x1f080082, 0x21820820, 0x763214), (false, 0x1f100104, 0x21820820, 0x75321)]
def childPack_37_20 : List GatePacket := [(false, 0x1f100104, 0x21820820, 0x753214), (true, 0x1e78001e, 0x21820820, 0x765432), (true, 0x1e78001e, 0x21820820, 0x7654321), (true, 0x1f7c07c0, 0x21820820, 0x765431)]
def childPack_37_24 : List GatePacket := [(true, 0x1f7c07c0, 0x21820820, 0x7654312), (true, 0x1f0007df, 0x21820820, 0x765421), (true, 0x1f0007df, 0x21820820, 0x7654213)]

def restore_37 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_37.2.ws cell target lanes ticket

def childGroups_37 : List (List GatePacket) := [childPack_37_0, childPack_37_4, childPack_37_8, childPack_37_12, childPack_37_16, childPack_37_20, childPack_37_24]

def childReject_37 (ticket : GatePacket) : Bool :=
  let s := restore_37 ticket
  !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_37 : childGroups_37.flatten.map restore_37 = restart_37 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_37_0 : childPack_37_0.all childReject_37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_37_4 : childPack_37_4.all childReject_37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_37_8 : childPack_37_8.all childReject_37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_37_12 : childPack_37_12.all childReject_37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_37_16 : childPack_37_16.all childReject_37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_37_20 : childPack_37_20.all childReject_37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_37_24 : childPack_37_24.all childReject_37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_37 : restart_37.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 c.1 c.2) = true := by
  rw [← child_frontier_37]
  have checks : childGroups_37.all (fun g => g.all childReject_37) = true := by
    simp only [childGroups_37, List.all_cons, List.all_nil, verified_childPack_37_0, verified_childPack_37_4, verified_childPack_37_8, verified_childPack_37_12, verified_childPack_37_16, verified_childPack_37_20, verified_childPack_37_24, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_37 : isGoalW target stalledParent_37.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_37 : batchCompute 10 (packetGroup_7.getD 2 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 7 stalledParent_37
    missedGoal_37 children_done_37

end PEqualNP.Lease125030FastLower.PlainOne
