import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_78_0 : List GatePacket := [(false, 0xa, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x87654231), (false, 0x28a28003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8765423)]
def childPack_78_2 : List GatePacket := [(false, 0x28a28003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x87654231), (false, 0x28afc000a, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x876532)]
def childPack_78_4 : List GatePacket := [(false, 0x28afc000a, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8765321), (false, 0xa000000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8764325)]
def childPack_78_6 : List GatePacket := [(false, 0xa000000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x87643251), (false, 0x2bf28000a, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x87643251)]
def childPack_78_8 : List GatePacket := [(false, 0x2cb2c000b, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8754321), (false, 0x2cb2c000b, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x8754326)]
def childPack_78_10 : List GatePacket := [(false, 0x2cb2c000b, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x87543261), (false, 0x69a68001a, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8654321)]
def childPack_78_12 : List GatePacket := [(false, 0xaaaa8002a, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x7654321), (false, 0x492480012, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x865431)]
def childPack_78_14 : List GatePacket := [(false, 0x8a2880022, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x765431), (false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x865421)]
def childPack_78_16 : List GatePacket := [(false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8654213), (false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x7654213)]
def childPack_78_18 : List GatePacket := [(false, 0x43f400010, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8643215), (false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x764321)]
def childPack_78_20 : List GatePacket := [(false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x7643215), (false, 0x451440011, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x8543216)]
def childPack_78_22 : List GatePacket := [(false, 0x861840021, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x7543216), (true, 0xd75d40035, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8765432)]
def childPack_78_24 : List GatePacket := [(true, 0xd75d40035, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x87654321), (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8765421)]
def childPack_78_26 : List GatePacket := [(true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x87654213), (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8764321)]
def childPack_78_28 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x87643215), (true, 0xfbef8003e, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x8754321)]

def restore_78 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_78.2.ws cell target lanes ticket

def childGroups_78 : List (List GatePacket) := [childPack_78_0, childPack_78_2, childPack_78_4, childPack_78_6, childPack_78_8, childPack_78_10, childPack_78_12, childPack_78_14, childPack_78_16, childPack_78_18, childPack_78_20, childPack_78_22, childPack_78_24, childPack_78_26, childPack_78_28]

def childReject_78 (ticket : GatePacket) : Bool :=
  let s := restore_78 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_78 : childGroups_78.flatten.map restore_78 = restart_78 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_78_0 : childPack_78_0.all childReject_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_78_2 : childPack_78_2.all childReject_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_78_4 : childPack_78_4.all childReject_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_78_6 : childPack_78_6.all childReject_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_78_8 : childPack_78_8.all childReject_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_78_10 : childPack_78_10.all childReject_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_78_12 : childPack_78_12.all childReject_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_78_14 : childPack_78_14.all childReject_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_78_16 : childPack_78_16.all childReject_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_78_18 : childPack_78_18.all childReject_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_78_20 : childPack_78_20.all childReject_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_78_22 : childPack_78_22.all childReject_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_78_24 : childPack_78_24.all childReject_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_78_26 : childPack_78_26.all childReject_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_78_28 : childPack_78_28.all childReject_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_78 : restart_78.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_78
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_78 (fun _ => rfl) childGroups_78 child_frontier_78
    ⟨verified_childPack_78_0, verified_childPack_78_2, verified_childPack_78_4, verified_childPack_78_6, verified_childPack_78_8, verified_childPack_78_10, verified_childPack_78_12, verified_childPack_78_14, verified_childPack_78_16, verified_childPack_78_18, verified_childPack_78_20, verified_childPack_78_22, verified_childPack_78_24, verified_childPack_78_26, verified_childPack_78_28, True.intro⟩

lemma missedGoal_78 : isGoalW target stalledParent_78.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_78 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_78.1 stalledParent_78.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_78 missedGoal_78 children_done_78

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_78 : batchCompute 11 (packetGroup_15.getD 3 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_15.getD 3 (false,0,0,0)) stalledParent_78 rfl rfl parentResult_78

end PEqualNP.Lease125030FastLower.SecondOmitOne
