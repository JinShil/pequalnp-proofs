import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_70_0 : List GatePacket := [(false, 0x83f80003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x765432), (false, 0x83f80003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x7654321)]
def childPack_70_2 : List GatePacket := [(false, 0x87f840021, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x7653241), (false, 0x8bf880022, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x764321)]
def childPack_70_4 : List GatePacket := [(false, 0x8bf880022, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x7643251), (false, 0xc3fc00030, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x654321)]
def childPack_70_6 : List GatePacket := [(true, 0x7c07c001f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x765432), (true, 0x7c07c001f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x7654321)]
def childPack_70_8 : List GatePacket := [(true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x765431), (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x7654312)]
def childPack_70_10 : List GatePacket := [(true, 0xfbef8003e, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x765321), (true, 0xf7df4003d, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x764321)]

def restore_70 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_70.2.ws cell target lanes ticket

def childGroups_70 : List (List GatePacket) := [childPack_70_0, childPack_70_2, childPack_70_4, childPack_70_6, childPack_70_8, childPack_70_10]

def childReject_70 (ticket : GatePacket) : Bool :=
  let s := restore_70 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_70 : childGroups_70.flatten.map restore_70 = restart_70 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_70_0 : childPack_70_0.all childReject_70 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_70_2 : childPack_70_2.all childReject_70 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_70_4 : childPack_70_4.all childReject_70 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_70_6 : childPack_70_6.all childReject_70 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_70_8 : childPack_70_8.all childReject_70 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_70_10 : childPack_70_10.all childReject_70 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_70 : restart_70.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_70
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_70 (fun _ => rfl) childGroups_70 child_frontier_70
    ⟨verified_childPack_70_0, verified_childPack_70_2, verified_childPack_70_4, verified_childPack_70_6, verified_childPack_70_8, verified_childPack_70_10, True.intro⟩

lemma missedGoal_70 : isGoalW target stalledParent_70.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_70 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_70.1 stalledParent_70.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_70 missedGoal_70 children_done_70

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_70 : batchCompute 11 (packetGroup_14.getD 0 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_14.getD 0 (false,0,0,0)) stalledParent_70 rfl rfl parentResult_70

end PEqualNP.Lease125030FastLower.SecondOmitOne
