import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_57_0 : List GatePacket := [(false, 0x7f04003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x98764325), (false, 0xc30c003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x98754326)]
def childPack_57_2 : List GatePacket := [(false, 0x24924003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x9865432), (false, 0x24924003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x98654321)]
def childPack_57_4 : List GatePacket := [(false, 0x45144003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x9765432), (false, 0x45144003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x97654321)]
def childPack_57_6 : List GatePacket := [(false, 0x86184003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8765432), (false, 0x86184003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87654321)]
def childPack_57_8 : List GatePacket := [(false, 0x8208003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x98754316), (false, 0x20820003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x9865431)]
def childPack_57_10 : List GatePacket := [(false, 0x20820003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x98654312), (false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x9765431)]
def childPack_57_12 : List GatePacket := [(false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x97654312), (false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8765431)]
def childPack_57_14 : List GatePacket := [(false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87654312), (false, 0x7f040001, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x98764215)]
def childPack_57_16 : List GatePacket := [(false, 0xc30c0003, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x9875421), (false, 0xc30c0003, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x98754216)]
def childPack_57_18 : List GatePacket := [(false, 0x82fc0002, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x98753216), (false, 0x208fc0008, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x9865321)]
def childPack_57_20 : List GatePacket := [(false, 0xbf080002, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x98743215), (false, 0xbf080002, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x987432165)]
def childPack_57_22 : List GatePacket := [(false, 0x43f400010, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x97643215), (false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8764321)]
def childPack_57_24 : List GatePacket := [(false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87643215), (false, 0x28a28000a, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x98543216)]
def childPack_57_26 : List GatePacket := [(false, 0x492480012, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x97543216), (false, 0x8a2880022, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x87543216)]
def childPack_57_28 : List GatePacket := [(true, 0xfbef80000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x98765432), (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x98765431)]
def childPack_57_30 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x98764321), (true, 0xf7df4003d, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x98754321)]

def restore_57 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_57.2.ws cell target lanes ticket

def childGroups_57 : List (List GatePacket) := [childPack_57_0, childPack_57_2, childPack_57_4, childPack_57_6, childPack_57_8, childPack_57_10, childPack_57_12, childPack_57_14, childPack_57_16, childPack_57_18, childPack_57_20, childPack_57_22, childPack_57_24, childPack_57_26, childPack_57_28, childPack_57_30]

def childReject_57 (ticket : GatePacket) : Bool :=
  let s := restore_57 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_57 : childGroups_57.flatten.map restore_57 = restart_57 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_57_0 : childPack_57_0.all childReject_57 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_57_2 : childPack_57_2.all childReject_57 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_57_4 : childPack_57_4.all childReject_57 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_57_6 : childPack_57_6.all childReject_57 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_57_8 : childPack_57_8.all childReject_57 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_57_10 : childPack_57_10.all childReject_57 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_57_12 : childPack_57_12.all childReject_57 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_57_14 : childPack_57_14.all childReject_57 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_57_16 : childPack_57_16.all childReject_57 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_57_18 : childPack_57_18.all childReject_57 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_57_20 : childPack_57_20.all childReject_57 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_57_22 : childPack_57_22.all childReject_57 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_57_24 : childPack_57_24.all childReject_57 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_57_26 : childPack_57_26.all childReject_57 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_57_28 : childPack_57_28.all childReject_57 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_57_30 : childPack_57_30.all childReject_57 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_57 : restart_57.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_57
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_57 (fun _ => rfl) childGroups_57 child_frontier_57
    ⟨verified_childPack_57_0, verified_childPack_57_2, verified_childPack_57_4, verified_childPack_57_6, verified_childPack_57_8, verified_childPack_57_10, verified_childPack_57_12, verified_childPack_57_14, verified_childPack_57_16, verified_childPack_57_18, verified_childPack_57_20, verified_childPack_57_22, verified_childPack_57_24, verified_childPack_57_26, verified_childPack_57_28, verified_childPack_57_30, True.intro⟩

lemma missedGoal_57 : isGoalW target stalledParent_57.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_57 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_57.1 stalledParent_57.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_57 missedGoal_57 children_done_57

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_57 : batchCompute 11 (packetGroup_11.getD 2 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_11.getD 2 (false,0,0,0)) stalledParent_57 rfl rfl parentResult_57

end PEqualNP.Lease125030FastLower.SecondOmitOne
