import FirstOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_70_0 : List GatePacket := [(false, 0x104107df, 0x820820861861860, 0x98765423), (false, 0x104107df, 0x820820861861860, 0x987654231)]
def childPack_70_2 : List GatePacket := [(false, 0x107d041f, 0x820820861861860, 0x9876532), (false, 0x107d041f, 0x820820861861860, 0x98765321)]
def childPack_70_4 : List GatePacket := [(false, 0x107d041f, 0x820820861861860, 0x98765324), (false, 0x107d041f, 0x820820861861860, 0x987653241)]
def childPack_70_6 : List GatePacket := [(false, 0x1f41041f, 0x820820861861860, 0x98764325), (false, 0x1f41041f, 0x820820861861860, 0x987643251)]
def childPack_70_8 : List GatePacket := [(false, 0x1451451f, 0x820820861861860, 0x97654321), (false, 0x1861861f, 0x820820861861860, 0x87654321)]
def childPack_70_10 : List GatePacket := [(false, 0x1f00001f, 0x820820861861860, 0x98764312), (false, 0x1f00001f, 0x820820861861860, 0x98764315)]
def childPack_70_12 : List GatePacket := [(false, 0x1f00001f, 0x820820861861860, 0x987643152), (false, 0x1f0007c0, 0x820820861861860, 0x98764213)]
def childPack_70_14 : List GatePacket := [(false, 0x1f0007c0, 0x820820861861860, 0x98764215), (false, 0x1f0007c0, 0x820820861861860, 0x987642153)]
def childPack_70_16 : List GatePacket := [(false, 0x1f7c0000, 0x820820861861860, 0x98763214), (false, 0x1f7c0000, 0x820820861861860, 0x98763215)]
def childPack_70_18 : List GatePacket := [(false, 0x1f7c0000, 0x820820861861860, 0x987632154), (false, 0x1f041041, 0x820820861861860, 0x9874321)]
def childPack_70_20 : List GatePacket := [(false, 0x1f041041, 0x820820861861860, 0x98743215), (false, 0x1f082082, 0x820820861861860, 0x98643215)]
def childPack_70_22 : List GatePacket := [(false, 0x1f104104, 0x820820861861860, 0x97643215), (false, 0x1f208208, 0x820820861861860, 0x8764321)]
def childPack_70_24 : List GatePacket := [(false, 0x1f208208, 0x820820861861860, 0x87643215), (true, 0xf3cf3c0, 0x820820861861860, 0x98765432)]
def childPack_70_26 : List GatePacket := [(true, 0xf3cf3c0, 0x820820861861860, 0x987654321), (true, 0x1f7df7c0, 0x820820861861860, 0x98765431)]
def childPack_70_28 : List GatePacket := [(true, 0x1f7df7c0, 0x820820861861860, 0x987654312), (true, 0x1f7df01f, 0x820820861861860, 0x98765421)]
def childPack_70_30 : List GatePacket := [(true, 0x1f7df01f, 0x820820861861860, 0x987654213), (true, 0x1f01f7df, 0x820820861861860, 0x98765321)]
def childPack_70_32 : List GatePacket := [(true, 0x1f01f7df, 0x820820861861860, 0x987653214)]

def restore_70 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_70.2.ws cell target lanes ticket

def childGroups_70 : List (List GatePacket) := [childPack_70_0, childPack_70_2, childPack_70_4, childPack_70_6, childPack_70_8, childPack_70_10, childPack_70_12, childPack_70_14, childPack_70_16, childPack_70_18, childPack_70_20, childPack_70_22, childPack_70_24, childPack_70_26, childPack_70_28, childPack_70_30, childPack_70_32]

def childReject_70 (ticket : GatePacket) : Bool :=
  let s := restore_70 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_70 : childGroups_70.flatten.map restore_70 = restart_70 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_70_0 : childPack_70_0.all childReject_70 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_70_2 : childPack_70_2.all childReject_70 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_70_4 : childPack_70_4.all childReject_70 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_70_6 : childPack_70_6.all childReject_70 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_70_8 : childPack_70_8.all childReject_70 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_70_10 : childPack_70_10.all childReject_70 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_70_12 : childPack_70_12.all childReject_70 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_70_14 : childPack_70_14.all childReject_70 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_70_16 : childPack_70_16.all childReject_70 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_70_18 : childPack_70_18.all childReject_70 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_70_20 : childPack_70_20.all childReject_70 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_70_22 : childPack_70_22.all childReject_70 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_70_24 : childPack_70_24.all childReject_70 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_70_26 : childPack_70_26.all childReject_70 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_70_28 : childPack_70_28.all childReject_70 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_70_30 : childPack_70_30.all childReject_70 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_70_32 : childPack_70_32.all childReject_70 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_70 : restart_70.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_70
    (fun c => !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_70 (fun _ => rfl) childGroups_70 child_frontier_70
    ⟨verified_childPack_70_0, verified_childPack_70_2, verified_childPack_70_4, verified_childPack_70_6, verified_childPack_70_8, verified_childPack_70_10, verified_childPack_70_12, verified_childPack_70_14, verified_childPack_70_16, verified_childPack_70_18, verified_childPack_70_20, verified_childPack_70_22, verified_childPack_70_24, verified_childPack_70_26, verified_childPack_70_28, verified_childPack_70_30, verified_childPack_70_32, True.intro⟩

lemma missedGoal_70 : isGoalW target stalledParent_70.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_70 :
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard
      (8+3) stalledParent_70.1 stalledParent_70.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8
    stalledParent_70 missedGoal_70 children_done_70

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_70 : batchCompute 11 (packetGroup_14.getD 0 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_14.getD 0 (false,0,0,0)) stalledParent_70 rfl rfl parentResult_70

end PEqualNP.Lease125030FastLower.FirstOmitOne
