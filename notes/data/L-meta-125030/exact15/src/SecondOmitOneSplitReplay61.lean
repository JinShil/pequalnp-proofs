import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_61_0 : List GatePacket := [(false, 0x410fc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x8765421), (false, 0x43f40003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x8765324)]
def childPack_61_2 : List GatePacket := [(false, 0x43f40003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x87653241), (false, 0x45144003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8764325)]
def childPack_61_4 : List GatePacket := [(false, 0x45144003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87643251), (false, 0x49248003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8754326)]
def childPack_61_6 : List GatePacket := [(false, 0x49248003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x87543261), (false, 0x61860003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x8654321)]
def childPack_61_8 : List GatePacket := [(false, 0xc30c0003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x7654321), (false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x765431)]
def childPack_61_10 : List GatePacket := [(false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x7654312), (false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x765321)]
def childPack_61_12 : List GatePacket := [(false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x7653214), (false, 0x861840021, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x7643215)]
def childPack_61_14 : List GatePacket := [(false, 0x8a2880022, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x7543216), (true, 0xbefbc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x8765432)]
def childPack_61_16 : List GatePacket := [(true, 0xbefbc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x87654321), (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x8765431)]
def childPack_61_18 : List GatePacket := [(true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x87654312), (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x8765321)]
def childPack_61_20 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x87653214), (true, 0xfbef8003e, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8764321)]
def childPack_61_22 : List GatePacket := [(true, 0xf7df4003d, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8754321)]

def restore_61 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_61.2.ws cell target lanes ticket

def childGroups_61 : List (List GatePacket) := [childPack_61_0, childPack_61_2, childPack_61_4, childPack_61_6, childPack_61_8, childPack_61_10, childPack_61_12, childPack_61_14, childPack_61_16, childPack_61_18, childPack_61_20, childPack_61_22]

def childReject_61 (ticket : GatePacket) : Bool :=
  let s := restore_61 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_61 : childGroups_61.flatten.map restore_61 = restart_61 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_61_0 : childPack_61_0.all childReject_61 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_61_2 : childPack_61_2.all childReject_61 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_61_4 : childPack_61_4.all childReject_61 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_61_6 : childPack_61_6.all childReject_61 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_61_8 : childPack_61_8.all childReject_61 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_61_10 : childPack_61_10.all childReject_61 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_61_12 : childPack_61_12.all childReject_61 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_61_14 : childPack_61_14.all childReject_61 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_61_16 : childPack_61_16.all childReject_61 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_61_18 : childPack_61_18.all childReject_61 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_61_20 : childPack_61_20.all childReject_61 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_61_22 : childPack_61_22.all childReject_61 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_61 : restart_61.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_61
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_61 (fun _ => rfl) childGroups_61 child_frontier_61
    ⟨verified_childPack_61_0, verified_childPack_61_2, verified_childPack_61_4, verified_childPack_61_6, verified_childPack_61_8, verified_childPack_61_10, verified_childPack_61_12, verified_childPack_61_14, verified_childPack_61_16, verified_childPack_61_18, verified_childPack_61_20, verified_childPack_61_22, True.intro⟩

lemma missedGoal_61 : isGoalW target stalledParent_61.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_61 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_61.1 stalledParent_61.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_61 missedGoal_61 children_done_61

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_61 : batchCompute 11 (packetGroup_12.getD 1 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_12.getD 1 (false,0,0,0)) stalledParent_61 rfl rfl parentResult_61

end PEqualNP.Lease125030FastLower.SecondOmitOne
