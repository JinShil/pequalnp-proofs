import FirstOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_75_0 : List GatePacket := [(false, 0x1f0007df, 0x820820861861860, 0xa9876532), (false, 0x1f0007df, 0x820820861861860, 0xa98765321)]
def childPack_75_2 : List GatePacket := [(false, 0x1f0007df, 0x820820861861860, 0xa98765324), (false, 0x1f7c07c0, 0x820820861861860, 0xa9876432)]
def childPack_75_4 : List GatePacket := [(false, 0x1f7c07c0, 0x820820861861860, 0xa98764321), (false, 0x1f7c07c0, 0x820820861861860, 0xa98764325)]
def childPack_75_6 : List GatePacket := [(false, 0x1f0417c1, 0x820820861861860, 0xa9875432), (false, 0x1f0827c2, 0x820820861861860, 0xa9865432)]
def childPack_75_8 : List GatePacket := [(false, 0x1f1047c4, 0x820820861861860, 0xa9765432), (false, 0x1f2087c8, 0x820820861861860, 0xa8765432)]
def childPack_75_10 : List GatePacket := [(false, 0x10000400, 0x820820821861860, 0x98765432), (false, 0x10000400, 0x820820821861860, 0x987654321)]
def childPack_75_12 : List GatePacket := [(false, 0x1f4107d0, 0x820820861861860, 0x98765432), (false, 0x1f4107d0, 0x820820861861860, 0x987654321)]
def childPack_75_14 : List GatePacket := [(false, 0x1f4107d0, 0x820820821861860, 0x98765432a), (false, 0x1f7c0000, 0x820820861861860, 0xa9876421)]
def childPack_75_16 : List GatePacket := [(false, 0x1f7c0000, 0x820820861861860, 0xa98764213), (false, 0x1f7c0000, 0x820820861861860, 0xa98764215)]
def childPack_75_18 : List GatePacket := [(false, 0x1f041041, 0x820820861861860, 0xa9875421), (false, 0x1f041041, 0x820820861861860, 0xa98754213)]
def childPack_75_20 : List GatePacket := [(false, 0x1f082082, 0x820820861861860, 0xa9865421), (false, 0x1f082082, 0x820820861861860, 0xa98654213)]
def childPack_75_22 : List GatePacket := [(false, 0x1f104104, 0x820820861861860, 0xa9765421), (false, 0x1f104104, 0x820820861861860, 0xa97654213)]
def childPack_75_24 : List GatePacket := [(false, 0x1f208208, 0x820820861861860, 0xa8765421), (false, 0x1f208208, 0x820820861861860, 0xa87654213)]
def childPack_75_26 : List GatePacket := [(false, 0x1f410410, 0x820820861861860, 0x98765421), (false, 0x1f410410, 0x820820861861860, 0x987654213)]
def childPack_75_28 : List GatePacket := [(false, 0x1f410410, 0x820820821861860, 0x98765421a), (true, 0x7df01f, 0x820820861861860, 0xa98765432)]
def childPack_75_30 : List GatePacket := [(true, 0x1f7df01f, 0x820820861861860, 0xa98765431), (true, 0x1f7df7c0, 0x820820861861860, 0xa98765321)]
def childPack_75_32 : List GatePacket := [(true, 0x1f01f7df, 0x820820861861860, 0xa98764321)]

def restore_75 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_75.2.ws cell target lanes ticket

def childGroups_75 : List (List GatePacket) := [childPack_75_0, childPack_75_2, childPack_75_4, childPack_75_6, childPack_75_8, childPack_75_10, childPack_75_12, childPack_75_14, childPack_75_16, childPack_75_18, childPack_75_20, childPack_75_22, childPack_75_24, childPack_75_26, childPack_75_28, childPack_75_30, childPack_75_32]

def childReject_75 (ticket : GatePacket) : Bool :=
  let s := restore_75 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_75 : childGroups_75.flatten.map restore_75 = restart_75 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_75_0 : childPack_75_0.all childReject_75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_75_2 : childPack_75_2.all childReject_75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_75_4 : childPack_75_4.all childReject_75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_75_6 : childPack_75_6.all childReject_75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_75_8 : childPack_75_8.all childReject_75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_75_10 : childPack_75_10.all childReject_75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_75_12 : childPack_75_12.all childReject_75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_75_14 : childPack_75_14.all childReject_75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_75_16 : childPack_75_16.all childReject_75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_75_18 : childPack_75_18.all childReject_75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_75_20 : childPack_75_20.all childReject_75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_75_22 : childPack_75_22.all childReject_75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_75_24 : childPack_75_24.all childReject_75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_75_26 : childPack_75_26.all childReject_75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_75_28 : childPack_75_28.all childReject_75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_75_30 : childPack_75_30.all childReject_75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_75_32 : childPack_75_32.all childReject_75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_75 : restart_75.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_75
    (fun c => !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_75 (fun _ => rfl) childGroups_75 child_frontier_75
    ⟨verified_childPack_75_0, verified_childPack_75_2, verified_childPack_75_4, verified_childPack_75_6, verified_childPack_75_8, verified_childPack_75_10, verified_childPack_75_12, verified_childPack_75_14, verified_childPack_75_16, verified_childPack_75_18, verified_childPack_75_20, verified_childPack_75_22, verified_childPack_75_24, verified_childPack_75_26, verified_childPack_75_28, verified_childPack_75_30, verified_childPack_75_32, True.intro⟩

lemma missedGoal_75 : isGoalW target stalledParent_75.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_75 :
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard
      (8+3) stalledParent_75.1 stalledParent_75.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8
    stalledParent_75 missedGoal_75 children_done_75

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_75 : batchCompute 11 (packetGroup_15.getD 0 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_15.getD 0 (false,0,0,0)) stalledParent_75 rfl rfl parentResult_75

end PEqualNP.Lease125030FastLower.FirstOmitOne
