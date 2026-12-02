import PlainOneSplitData
namespace PEqualNP.Lease125030FastLower.PlainOne
open PEqualNP.Lease125030FastLower

def childPack_219_0 : List GatePacket := [(false, 0x1f0407c1, 0x20820820, 0x9876432), (false, 0x1f0807c2, 0x20820820, 0x9875432), (false, 0x1f1007c4, 0x20820820, 0x9865432), (false, 0x1f2007c8, 0x20820820, 0x9765432)]
def childPack_219_4 : List GatePacket := [(false, 0x1f4007d0, 0x20820820, 0x8765432), (true, 0x1f7c001f, 0x20820820, 0x987654312)]

def restore_219 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_219.2.ws cell target lanes ticket

def childGroups_219 : List (List GatePacket) := [childPack_219_0, childPack_219_4]

def childReject_219 (ticket : GatePacket) : Bool :=
  let s := restore_219 ticket
  !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_219 : childGroups_219.flatten.map restore_219 = restart_219 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_219_0 : childPack_219_0.all childReject_219 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_219_4 : childPack_219_4.all childReject_219 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_219 : restart_219.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 c.1 c.2) = true := by
  rw [← child_frontier_219]
  have checks : childGroups_219.all (fun g => g.all childReject_219) = true := by
    simp only [childGroups_219, List.all_cons, List.all_nil, verified_childPack_219_0, verified_childPack_219_4, Bool.and_self]
  apply List.all_eq_true.mpr
  intro x hmem
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨g, member, inside⟩ := List.mem_flatten.mp present
  exact List.all_eq_true.mp (List.all_eq_true.mp checks g member) entry inside

lemma missedGoal_219 : isGoalW target stalledParent_219.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_219 : batchCompute 10 (packetGroup_43.getD 4 (false,0,0,0)) = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 7 stalledParent_219
    missedGoal_219 children_done_219

end PEqualNP.Lease125030FastLower.PlainOne
