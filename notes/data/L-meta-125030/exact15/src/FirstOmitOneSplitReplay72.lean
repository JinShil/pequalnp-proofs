import FirstOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_72_0 : List GatePacket := [(false, 0x104107df, 0x820820821861860, 0xa98765324), (false, 0x107d041f, 0x820820821861860, 0xa9876432)]
def childPack_72_2 : List GatePacket := [(false, 0x107d041f, 0x820820821861860, 0xa98764321), (false, 0x107d041f, 0x820820821861860, 0xa98764325)]
def childPack_72_4 : List GatePacket := [(false, 0x1f41041f, 0x820820821861860, 0xa98754326), (false, 0x1145145f, 0x820820821861860, 0xa9865432)]
def childPack_72_6 : List GatePacket := [(false, 0x1145145f, 0x820820821861860, 0xa98654321), (false, 0x1249249f, 0x820820821861860, 0xa9765432)]
def childPack_72_8 : List GatePacket := [(false, 0x1249249f, 0x820820821861860, 0xa97654321), (false, 0x1451451f, 0x820820821861860, 0xa8765432)]
def childPack_72_10 : List GatePacket := [(false, 0x1451451f, 0x820820821861860, 0xa87654321), (false, 0x1861861f, 0x820820821861860, 0x98765432)]
def childPack_72_12 : List GatePacket := [(false, 0x1861861f, 0x820820821861860, 0x987654321), (false, 0x1f00001f, 0x820820821861860, 0xa98754312)]
def childPack_72_14 : List GatePacket := [(false, 0x1f00001f, 0x820820821861860, 0xa98754316), (false, 0x104107d0, 0x820820821861860, 0xa98765214)]
def childPack_72_16 : List GatePacket := [(false, 0x107d0410, 0x820820821861860, 0xa9876421), (false, 0x107d0410, 0x820820821861860, 0xa98764215)]
def childPack_72_18 : List GatePacket := [(false, 0x1f410410, 0x820820821861860, 0xa98754216), (false, 0x14514514, 0x820820821861860, 0xa8765421)]
def childPack_72_20 : List GatePacket := [(false, 0x18618618, 0x820820821861860, 0x98765421), (false, 0x1f041041, 0x820820821861860, 0xa9854321)]
def childPack_72_22 : List GatePacket := [(false, 0x1f041041, 0x820820821861860, 0xa98543216), (false, 0x1f082082, 0x820820821861860, 0xa97543216)]
def childPack_72_24 : List GatePacket := [(false, 0x1f104104, 0x820820821861860, 0xa87543216), (false, 0x1f208208, 0x820820821861860, 0x98754321)]
def childPack_72_26 : List GatePacket := [(false, 0x1f208208, 0x820820821861860, 0x987543216), (true, 0xf3cf3c0, 0x820820821861860, 0xa98765432)]
def childPack_72_28 : List GatePacket := [(true, 0x1f7df7c0, 0x820820821861860, 0xa98765431), (true, 0x1f7df01f, 0x820820821861860, 0xa98765321)]
def childPack_72_30 : List GatePacket := [(true, 0x1f01f7df, 0x820820821861860, 0xa98764321)]

def restore_72 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_72.2.ws cell target lanes ticket

def childGroups_72 : List (List GatePacket) := [childPack_72_0, childPack_72_2, childPack_72_4, childPack_72_6, childPack_72_8, childPack_72_10, childPack_72_12, childPack_72_14, childPack_72_16, childPack_72_18, childPack_72_20, childPack_72_22, childPack_72_24, childPack_72_26, childPack_72_28, childPack_72_30]

def childReject_72 (ticket : GatePacket) : Bool :=
  let s := restore_72 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_72 : childGroups_72.flatten.map restore_72 = restart_72 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_72_0 : childPack_72_0.all childReject_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_72_2 : childPack_72_2.all childReject_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_72_4 : childPack_72_4.all childReject_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_72_6 : childPack_72_6.all childReject_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_72_8 : childPack_72_8.all childReject_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_72_10 : childPack_72_10.all childReject_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_72_12 : childPack_72_12.all childReject_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_72_14 : childPack_72_14.all childReject_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_72_16 : childPack_72_16.all childReject_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_72_18 : childPack_72_18.all childReject_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_72_20 : childPack_72_20.all childReject_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_72_22 : childPack_72_22.all childReject_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_72_24 : childPack_72_24.all childReject_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_72_26 : childPack_72_26.all childReject_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_72_28 : childPack_72_28.all childReject_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_72_30 : childPack_72_30.all childReject_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_72 : restart_72.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_72
    (fun c => !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_72 (fun _ => rfl) childGroups_72 child_frontier_72
    ⟨verified_childPack_72_0, verified_childPack_72_2, verified_childPack_72_4, verified_childPack_72_6, verified_childPack_72_8, verified_childPack_72_10, verified_childPack_72_12, verified_childPack_72_14, verified_childPack_72_16, verified_childPack_72_18, verified_childPack_72_20, verified_childPack_72_22, verified_childPack_72_24, verified_childPack_72_26, verified_childPack_72_28, verified_childPack_72_30, True.intro⟩

lemma missedGoal_72 : isGoalW target stalledParent_72.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_72 :
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard
      (8+3) stalledParent_72.1 stalledParent_72.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8
    stalledParent_72 missedGoal_72 children_done_72

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_72 : batchCompute 11 (packetGroup_14.getD 2 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_14.getD 2 (false,0,0,0)) stalledParent_72 rfl rfl parentResult_72

end PEqualNP.Lease125030FastLower.FirstOmitOne
