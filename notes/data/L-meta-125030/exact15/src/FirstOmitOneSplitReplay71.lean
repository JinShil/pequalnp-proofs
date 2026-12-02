import FirstOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_71_0 : List GatePacket := [(false, 0x104107df, 0x820820821861860, 0x98765423), (false, 0x104107df, 0x820820821861860, 0x987654231)]
def childPack_71_2 : List GatePacket := [(false, 0x107d041f, 0x820820821861860, 0x98765321), (false, 0x107d041f, 0x820820821861860, 0x98765324)]
def childPack_71_4 : List GatePacket := [(false, 0x107d041f, 0x820820821861860, 0x987653241), (false, 0x1f41041f, 0x820820821861860, 0x98764325)]
def childPack_71_6 : List GatePacket := [(false, 0x1f41041f, 0x820820821861860, 0x987643251), (false, 0x1145145f, 0x820820821861860, 0x98754321)]
def childPack_71_8 : List GatePacket := [(false, 0x1249249f, 0x820820821861860, 0x98654321), (false, 0x1451451f, 0x820820821861860, 0x9765432)]
def childPack_71_10 : List GatePacket := [(false, 0x1451451f, 0x820820821861860, 0x97654321), (false, 0x1861861f, 0x820820821861860, 0x8765432)]
def childPack_71_12 : List GatePacket := [(false, 0x1861861f, 0x820820821861860, 0x87654321), (false, 0x104107d0, 0x820820821861860, 0x98765413)]
def childPack_71_14 : List GatePacket := [(false, 0x107d0410, 0x820820821861860, 0x9876531), (false, 0x107d0410, 0x820820821861860, 0x98765314)]
def childPack_71_16 : List GatePacket := [(false, 0x1f410410, 0x820820821861860, 0x98764315), (false, 0x14514514, 0x820820821861860, 0x9765431)]
def childPack_71_18 : List GatePacket := [(false, 0x18618618, 0x820820821861860, 0x8765431), (false, 0x1f0007c0, 0x820820821861860, 0x98764213)]
def childPack_71_20 : List GatePacket := [(false, 0x1f0007c0, 0x820820821861860, 0x98764215), (false, 0x1f0007c0, 0x820820821861860, 0x987642153)]
def childPack_71_22 : List GatePacket := [(false, 0x1f7c0000, 0x820820821861860, 0x98763214), (false, 0x1f7c0000, 0x820820821861860, 0x98763215)]
def childPack_71_24 : List GatePacket := [(false, 0x1f7c0000, 0x820820821861860, 0x987632154), (false, 0x1f041041, 0x820820821861860, 0x9874321)]
def childPack_71_26 : List GatePacket := [(false, 0x1f041041, 0x820820821861860, 0x98743215), (false, 0x1f082082, 0x820820821861860, 0x98643215)]
def childPack_71_28 : List GatePacket := [(false, 0x1f104104, 0x820820821861860, 0x97643215), (false, 0x1f208208, 0x820820821861860, 0x8764321)]
def childPack_71_30 : List GatePacket := [(false, 0x1f208208, 0x820820821861860, 0x87643215), (true, 0xf3cf3c0, 0x820820821861860, 0x98765432)]
def childPack_71_32 : List GatePacket := [(true, 0xf3cf3c0, 0x820820821861860, 0x987654321), (true, 0x1f7df01f, 0x820820821861860, 0x98765421)]
def childPack_71_34 : List GatePacket := [(true, 0x1f7df01f, 0x820820821861860, 0x987654213), (true, 0x1f01f7df, 0x820820821861860, 0x98765321)]
def childPack_71_36 : List GatePacket := [(true, 0x1f01f7df, 0x820820821861860, 0x987653214)]

def restore_71 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_71.2.ws cell target lanes ticket

def childGroups_71 : List (List GatePacket) := [childPack_71_0, childPack_71_2, childPack_71_4, childPack_71_6, childPack_71_8, childPack_71_10, childPack_71_12, childPack_71_14, childPack_71_16, childPack_71_18, childPack_71_20, childPack_71_22, childPack_71_24, childPack_71_26, childPack_71_28, childPack_71_30, childPack_71_32, childPack_71_34, childPack_71_36]

def childReject_71 (ticket : GatePacket) : Bool :=
  let s := restore_71 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_71 : childGroups_71.flatten.map restore_71 = restart_71 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_71_0 : childPack_71_0.all childReject_71 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_71_2 : childPack_71_2.all childReject_71 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_71_4 : childPack_71_4.all childReject_71 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_71_6 : childPack_71_6.all childReject_71 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_71_8 : childPack_71_8.all childReject_71 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_71_10 : childPack_71_10.all childReject_71 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_71_12 : childPack_71_12.all childReject_71 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_71_14 : childPack_71_14.all childReject_71 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_71_16 : childPack_71_16.all childReject_71 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_71_18 : childPack_71_18.all childReject_71 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_71_20 : childPack_71_20.all childReject_71 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_71_22 : childPack_71_22.all childReject_71 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_71_24 : childPack_71_24.all childReject_71 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_71_26 : childPack_71_26.all childReject_71 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_71_28 : childPack_71_28.all childReject_71 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_71_30 : childPack_71_30.all childReject_71 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_71_32 : childPack_71_32.all childReject_71 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_71_34 : childPack_71_34.all childReject_71 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_71_36 : childPack_71_36.all childReject_71 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_71 : restart_71.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_71
    (fun c => !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_71 (fun _ => rfl) childGroups_71 child_frontier_71
    ⟨verified_childPack_71_0, verified_childPack_71_2, verified_childPack_71_4, verified_childPack_71_6, verified_childPack_71_8, verified_childPack_71_10, verified_childPack_71_12, verified_childPack_71_14, verified_childPack_71_16, verified_childPack_71_18, verified_childPack_71_20, verified_childPack_71_22, verified_childPack_71_24, verified_childPack_71_26, verified_childPack_71_28, verified_childPack_71_30, verified_childPack_71_32, verified_childPack_71_34, verified_childPack_71_36, True.intro⟩

lemma missedGoal_71 : isGoalW target stalledParent_71.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_71 :
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard
      (8+3) stalledParent_71.1 stalledParent_71.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8
    stalledParent_71 missedGoal_71 children_done_71

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_71 : batchCompute 11 (packetGroup_14.getD 1 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_14.getD 1 (false,0,0,0)) stalledParent_71 rfl rfl parentResult_71

end PEqualNP.Lease125030FastLower.FirstOmitOne
