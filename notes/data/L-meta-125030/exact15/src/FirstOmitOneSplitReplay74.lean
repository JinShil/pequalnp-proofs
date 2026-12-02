import FirstOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_74_0 : List GatePacket := [(false, 0x1f0007df, 0x820820861861860, 0x98765421), (false, 0x1f0007df, 0x820820861861860, 0x98765423)]
def childPack_74_2 : List GatePacket := [(false, 0x1f7c07c0, 0x820820861861860, 0x98765321), (false, 0x1f7c07c0, 0x820820861861860, 0x98765324)]
def childPack_74_4 : List GatePacket := [(false, 0x1f0417c1, 0x820820861861860, 0x98764321), (false, 0x1f0827c2, 0x820820861861860, 0x9875432)]
def childPack_74_6 : List GatePacket := [(false, 0x1f0827c2, 0x820820861861860, 0x98754321), (false, 0x1f1047c4, 0x820820861861860, 0x9865432)]
def childPack_74_8 : List GatePacket := [(false, 0x1f1047c4, 0x820820861861860, 0x98654321), (false, 0x1f2087c8, 0x820820861861860, 0x97654321)]
def childPack_74_10 : List GatePacket := [(false, 0x10000400, 0x820820821861860, 0x87654321), (false, 0x1f4107d0, 0x820820861861860, 0x87654321)]
def childPack_74_12 : List GatePacket := [(false, 0x1f7c0000, 0x820820861861860, 0x9876531), (false, 0x1f7c0000, 0x820820861861860, 0x98765312)]
def childPack_74_14 : List GatePacket := [(false, 0x1f7c0000, 0x820820861861860, 0x98765314), (false, 0x1f7c0000, 0x820820861861860, 0x987653142)]
def childPack_74_16 : List GatePacket := [(false, 0x1f041041, 0x820820861861860, 0x98764312), (false, 0x1f082082, 0x820820861861860, 0x98754312)]
def childPack_74_18 : List GatePacket := [(false, 0x1f104104, 0x820820861861860, 0x98654312), (false, 0x1f208208, 0x820820861861860, 0x97654312)]
def childPack_74_20 : List GatePacket := [(false, 0x1f410410, 0x820820861861860, 0x8765431), (false, 0x1f410410, 0x820820861861860, 0x87654312)]
def childPack_74_22 : List GatePacket := [(false, 0x1f410410, 0x820820821861860, 0x87654319), (false, 0x1f410410, 0x820820821861860, 0x876543192)]
def childPack_74_24 : List GatePacket := [(true, 0x7df01f, 0x820820861861860, 0x98765432), (true, 0x1f7df7c0, 0x820820861861860, 0x98765421)]
def childPack_74_26 : List GatePacket := [(true, 0x1f01f7df, 0x820820861861860, 0x98765321)]

def restore_74 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_74.2.ws cell target lanes ticket

def childGroups_74 : List (List GatePacket) := [childPack_74_0, childPack_74_2, childPack_74_4, childPack_74_6, childPack_74_8, childPack_74_10, childPack_74_12, childPack_74_14, childPack_74_16, childPack_74_18, childPack_74_20, childPack_74_22, childPack_74_24, childPack_74_26]

def childReject_74 (ticket : GatePacket) : Bool :=
  let s := restore_74 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_74 : childGroups_74.flatten.map restore_74 = restart_74 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_74_0 : childPack_74_0.all childReject_74 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_74_2 : childPack_74_2.all childReject_74 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_74_4 : childPack_74_4.all childReject_74 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_74_6 : childPack_74_6.all childReject_74 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_74_8 : childPack_74_8.all childReject_74 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_74_10 : childPack_74_10.all childReject_74 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_74_12 : childPack_74_12.all childReject_74 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_74_14 : childPack_74_14.all childReject_74 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_74_16 : childPack_74_16.all childReject_74 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_74_18 : childPack_74_18.all childReject_74 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_74_20 : childPack_74_20.all childReject_74 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_74_22 : childPack_74_22.all childReject_74 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_74_24 : childPack_74_24.all childReject_74 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_74_26 : childPack_74_26.all childReject_74 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_74 : restart_74.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_74
    (fun c => !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_74 (fun _ => rfl) childGroups_74 child_frontier_74
    ⟨verified_childPack_74_0, verified_childPack_74_2, verified_childPack_74_4, verified_childPack_74_6, verified_childPack_74_8, verified_childPack_74_10, verified_childPack_74_12, verified_childPack_74_14, verified_childPack_74_16, verified_childPack_74_18, verified_childPack_74_20, verified_childPack_74_22, verified_childPack_74_24, verified_childPack_74_26, True.intro⟩

lemma missedGoal_74 : isGoalW target stalledParent_74.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_74 :
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard
      (8+3) stalledParent_74.1 stalledParent_74.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8
    stalledParent_74 missedGoal_74 children_done_74

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_74 : batchCompute 11 (packetGroup_14.getD 4 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_14.getD 4 (false,0,0,0)) stalledParent_74 rfl rfl parentResult_74

end PEqualNP.Lease125030FastLower.FirstOmitOne
