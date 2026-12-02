import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_60_0 : List GatePacket := [(false, 0x410fc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x765431), (false, 0x43f40003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x765423)]
def childPack_60_2 : List GatePacket := [(false, 0x43f40003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x7654231), (false, 0x45144003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x765324)]
def childPack_60_4 : List GatePacket := [(false, 0x45144003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x7653241), (false, 0x49248003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x7643251)]
def childPack_60_6 : List GatePacket := [(false, 0x61860003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x754321), (false, 0xc30c0003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x654321)]
def childPack_60_8 : List GatePacket := [(false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x654213), (false, 0x861840021, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x653214)]
def childPack_60_10 : List GatePacket := [(false, 0x8a2880022, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x643215), (true, 0xbefbc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x765432)]
def childPack_60_12 : List GatePacket := [(true, 0xbefbc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x7654321), (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x765421)]
def childPack_60_14 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x7654213), (true, 0xfbef8003e, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x765321)]
def childPack_60_16 : List GatePacket := [(true, 0xf7df4003d, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x764321)]

def restore_60 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_60.2.ws cell target lanes ticket

def childGroups_60 : List (List GatePacket) := [childPack_60_0, childPack_60_2, childPack_60_4, childPack_60_6, childPack_60_8, childPack_60_10, childPack_60_12, childPack_60_14, childPack_60_16]

def childReject_60 (ticket : GatePacket) : Bool :=
  let s := restore_60 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_60 : childGroups_60.flatten.map restore_60 = restart_60 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_60_0 : childPack_60_0.all childReject_60 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_60_2 : childPack_60_2.all childReject_60 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_60_4 : childPack_60_4.all childReject_60 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_60_6 : childPack_60_6.all childReject_60 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_60_8 : childPack_60_8.all childReject_60 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_60_10 : childPack_60_10.all childReject_60 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_60_12 : childPack_60_12.all childReject_60 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_60_14 : childPack_60_14.all childReject_60 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_60_16 : childPack_60_16.all childReject_60 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_60 : restart_60.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_60
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_60 (fun _ => rfl) childGroups_60 child_frontier_60
    ⟨verified_childPack_60_0, verified_childPack_60_2, verified_childPack_60_4, verified_childPack_60_6, verified_childPack_60_8, verified_childPack_60_10, verified_childPack_60_12, verified_childPack_60_14, verified_childPack_60_16, True.intro⟩

lemma missedGoal_60 : isGoalW target stalledParent_60.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_60 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_60.1 stalledParent_60.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_60 missedGoal_60 children_done_60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_60 : batchCompute 11 (packetGroup_12.getD 0 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_12.getD 0 (false,0,0,0)) stalledParent_60 rfl rfl parentResult_60

end PEqualNP.Lease125030FastLower.SecondOmitOne
