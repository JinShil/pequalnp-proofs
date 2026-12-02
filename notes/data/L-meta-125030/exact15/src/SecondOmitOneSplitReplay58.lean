import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_58_0 : List GatePacket := [(false, 0x82fc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x9876532), (false, 0x82fc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x98765321)]
def childPack_58_2 : List GatePacket := [(false, 0xbf08003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x98764325), (false, 0xc30c003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x98754326)]
def childPack_58_4 : List GatePacket := [(false, 0x28a28003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x9865432), (false, 0x28a28003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x98654321)]
def childPack_58_6 : List GatePacket := [(false, 0x49248003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x9765432), (false, 0x49248003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x97654321)]
def childPack_58_8 : List GatePacket := [(false, 0x8a288003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8765432), (false, 0x8a288003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x87654321)]
def childPack_58_10 : List GatePacket := [(false, 0x20820003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x9865431), (false, 0x20820003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x98654312)]
def childPack_58_12 : List GatePacket := [(false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x9765431), (false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x97654312)]
def childPack_58_14 : List GatePacket := [(false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8765431), (false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x87654312)]
def childPack_58_16 : List GatePacket := [(false, 0x82fc0002, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x9876521), (false, 0xbf080002, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x98764215)]
def childPack_58_18 : List GatePacket := [(false, 0xc30c0003, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x9875421), (false, 0xc30c0003, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x98754216)]
def childPack_58_20 : List GatePacket := [(false, 0x208fc0008, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x9865321), (false, 0x43f400010, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x97643215)]
def childPack_58_22 : List GatePacket := [(false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8764321), (false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x87643215)]
def childPack_58_24 : List GatePacket := [(false, 0x249240009, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x98543216), (false, 0x451440011, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x97543216)]
def childPack_58_26 : List GatePacket := [(false, 0x861840021, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x87543216), (true, 0xf7df40000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x98765432)]
def childPack_58_28 : List GatePacket := [(true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x98765431), (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x98764321)]
def childPack_58_30 : List GatePacket := [(true, 0xfbef8003e, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x98754321)]

def restore_58 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_58.2.ws cell target lanes ticket

def childGroups_58 : List (List GatePacket) := [childPack_58_0, childPack_58_2, childPack_58_4, childPack_58_6, childPack_58_8, childPack_58_10, childPack_58_12, childPack_58_14, childPack_58_16, childPack_58_18, childPack_58_20, childPack_58_22, childPack_58_24, childPack_58_26, childPack_58_28, childPack_58_30]

def childReject_58 (ticket : GatePacket) : Bool :=
  let s := restore_58 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_58 : childGroups_58.flatten.map restore_58 = restart_58 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_58_0 : childPack_58_0.all childReject_58 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_58_2 : childPack_58_2.all childReject_58 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_58_4 : childPack_58_4.all childReject_58 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_58_6 : childPack_58_6.all childReject_58 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_58_8 : childPack_58_8.all childReject_58 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_58_10 : childPack_58_10.all childReject_58 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_58_12 : childPack_58_12.all childReject_58 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_58_14 : childPack_58_14.all childReject_58 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_58_16 : childPack_58_16.all childReject_58 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_58_18 : childPack_58_18.all childReject_58 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_58_20 : childPack_58_20.all childReject_58 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_58_22 : childPack_58_22.all childReject_58 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_58_24 : childPack_58_24.all childReject_58 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_58_26 : childPack_58_26.all childReject_58 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_58_28 : childPack_58_28.all childReject_58 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_58_30 : childPack_58_30.all childReject_58 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_58 : restart_58.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_58
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_58 (fun _ => rfl) childGroups_58 child_frontier_58
    ⟨verified_childPack_58_0, verified_childPack_58_2, verified_childPack_58_4, verified_childPack_58_6, verified_childPack_58_8, verified_childPack_58_10, verified_childPack_58_12, verified_childPack_58_14, verified_childPack_58_16, verified_childPack_58_18, verified_childPack_58_20, verified_childPack_58_22, verified_childPack_58_24, verified_childPack_58_26, verified_childPack_58_28, verified_childPack_58_30, True.intro⟩

lemma missedGoal_58 : isGoalW target stalledParent_58.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_58 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_58.1 stalledParent_58.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_58 missedGoal_58 children_done_58

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_58 : batchCompute 11 (packetGroup_11.getD 3 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_11.getD 3 (false,0,0,0)) stalledParent_58 rfl rfl parentResult_58

end PEqualNP.Lease125030FastLower.SecondOmitOne
