import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_79_0 : List GatePacket := [(false, 0x12, (Nat.lor (Nat.shiftLeft 0x2282086 64) 0x860861821820821), 0x87654231), (false, 0x49248003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8765423)]
def childPack_79_2 : List GatePacket := [(false, 0x49248003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x87654231), (false, 0x492fc0012, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8765321)]
def childPack_79_4 : List GatePacket := [(false, 0x12000000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x87643251), (false, 0x4bf480012, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8764325)]
def childPack_79_6 : List GatePacket := [(false, 0x4bf480012, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x87643251), (false, 0x4d34c0013, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8754321)]
def childPack_79_8 : List GatePacket := [(false, 0x4d34c0013, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x8754326), (false, 0x4d34c0013, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x87543261)]
def childPack_79_10 : List GatePacket := [(false, 0x69a68001a, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8654321), (false, 0xcb2c80032, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x7654321)]
def childPack_79_12 : List GatePacket := [(false, 0x8a2880022, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x765431), (false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x7654213)]
def childPack_79_14 : List GatePacket := [(false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x764321), (false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x7643215)]
def childPack_79_16 : List GatePacket := [(false, 0x861840021, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x7543216), (true, 0xb6db4002d, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8765432)]
def childPack_79_18 : List GatePacket := [(true, 0xb6db4002d, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x87654321), (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8765421)]
def childPack_79_20 : List GatePacket := [(true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x87654213), (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8764321)]
def childPack_79_22 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x87643215), (true, 0xfbef8003e, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x8754321)]

def restore_79 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_79.2.ws cell target lanes ticket

def childGroups_79 : List (List GatePacket) := [childPack_79_0, childPack_79_2, childPack_79_4, childPack_79_6, childPack_79_8, childPack_79_10, childPack_79_12, childPack_79_14, childPack_79_16, childPack_79_18, childPack_79_20, childPack_79_22]

def childReject_79 (ticket : GatePacket) : Bool :=
  let s := restore_79 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_79 : childGroups_79.flatten.map restore_79 = restart_79 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_79_0 : childPack_79_0.all childReject_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_79_2 : childPack_79_2.all childReject_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_79_4 : childPack_79_4.all childReject_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_79_6 : childPack_79_6.all childReject_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_79_8 : childPack_79_8.all childReject_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_79_10 : childPack_79_10.all childReject_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_79_12 : childPack_79_12.all childReject_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_79_14 : childPack_79_14.all childReject_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_79_16 : childPack_79_16.all childReject_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_79_18 : childPack_79_18.all childReject_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_79_20 : childPack_79_20.all childReject_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_79_22 : childPack_79_22.all childReject_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_79 : restart_79.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_79
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_79 (fun _ => rfl) childGroups_79 child_frontier_79
    ⟨verified_childPack_79_0, verified_childPack_79_2, verified_childPack_79_4, verified_childPack_79_6, verified_childPack_79_8, verified_childPack_79_10, verified_childPack_79_12, verified_childPack_79_14, verified_childPack_79_16, verified_childPack_79_18, verified_childPack_79_20, verified_childPack_79_22, True.intro⟩

lemma missedGoal_79 : isGoalW target stalledParent_79.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_79 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_79.1 stalledParent_79.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_79 missedGoal_79 children_done_79

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_79 : batchCompute 11 (packetGroup_15.getD 4 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_15.getD 4 (false,0,0,0)) stalledParent_79 rfl rfl parentResult_79

end PEqualNP.Lease125030FastLower.SecondOmitOne
