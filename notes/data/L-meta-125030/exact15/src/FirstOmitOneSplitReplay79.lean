import FirstOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_79_0 : List GatePacket := [(false, 0x41f, 0x820820821861860, 0x9876542), (false, 0x41f, 0x820820821861860, 0x98765423)]
def childPack_79_2 : List GatePacket := [(false, 0x7c0400, 0x820820821861860, 0x9876532), (false, 0x7c0400, 0x820820821861860, 0x98765324)]
def childPack_79_4 : List GatePacket := [(false, 0x1f000400, 0x820820821861860, 0x9876432), (false, 0x1f000400, 0x820820821861860, 0x98764325)]
def childPack_79_6 : List GatePacket := [(false, 0x1041441, 0x820820821861860, 0x9875432), (false, 0x8208608, 0x820820821861860, 0x8765432)]
def childPack_79_8 : List GatePacket := [(false, 0x7df, 0x820820821861860, 0x98765412), (false, 0x7df, 0x820820821861860, 0x98765413)]
def childPack_79_10 : List GatePacket := [(false, 0x7c07c0, 0x820820821861860, 0x98765312), (false, 0x7c07c0, 0x820820821861860, 0x98765314)]
def childPack_79_12 : List GatePacket := [(false, 0x1f0007c0, 0x820820821861860, 0x98764312), (false, 0x1f0007c0, 0x820820821861860, 0x98764315)]
def childPack_79_14 : List GatePacket := [(false, 0x10417c1, 0x820820821861860, 0x98754312), (false, 0x20827c2, 0x820820821861860, 0x9865431)]
def childPack_79_16 : List GatePacket := [(false, 0x20827c2, 0x820820821861860, 0x98654312), (false, 0x41047c4, 0x820820821861860, 0x9765431)]
def childPack_79_18 : List GatePacket := [(false, 0x41047c4, 0x820820821861860, 0x97654312), (false, 0x82087c8, 0x820820821861860, 0x87654312)]
def childPack_79_20 : List GatePacket := [(false, 0x7c001f, 0x820820821861860, 0x98765213), (false, 0x7c001f, 0x820820821861860, 0x98765214)]
def childPack_79_22 : List GatePacket := [(false, 0x1f00001f, 0x820820821861860, 0x98764213), (false, 0x1f00001f, 0x820820821861860, 0x98764215)]
def childPack_79_24 : List GatePacket := [(false, 0x410411f, 0x820820821861860, 0x9765421), (false, 0x410411f, 0x820820821861860, 0x97654213)]
def childPack_79_26 : List GatePacket := [(false, 0x820821f, 0x820820821861860, 0x8765421), (false, 0x820821f, 0x820820821861860, 0x87654213)]
def childPack_79_28 : List GatePacket := [(false, 0x1f7c0000, 0x820820821861860, 0x98763214), (false, 0x1f7c0000, 0x820820821861860, 0x98763215)]
def childPack_79_30 : List GatePacket := [(false, 0x17c1041, 0x820820821861860, 0x9875321), (false, 0x17c1041, 0x820820821861860, 0x98753214)]
def childPack_79_32 : List GatePacket := [(false, 0x27c2082, 0x820820821861860, 0x9865321), (false, 0x27c2082, 0x820820821861860, 0x98653214)]
def childPack_79_34 : List GatePacket := [(false, 0x1f082082, 0x820820821861860, 0x98643215), (false, 0x1f104104, 0x820820821861860, 0x97643215)]
def childPack_79_36 : List GatePacket := [(true, 0x1f7df01f, 0x820820821861860, 0x98765431), (true, 0x1f7df7c0, 0x820820821861860, 0x98765421)]
def childPack_79_38 : List GatePacket := [(true, 0x1f01f7df, 0x820820821861860, 0x98765321), (true, 0x7df7df, 0x820820821861860, 0x98764321)]

def restore_79 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_79.2.ws cell target lanes ticket

def childGroups_79 : List (List GatePacket) := [childPack_79_0, childPack_79_2, childPack_79_4, childPack_79_6, childPack_79_8, childPack_79_10, childPack_79_12, childPack_79_14, childPack_79_16, childPack_79_18, childPack_79_20, childPack_79_22, childPack_79_24, childPack_79_26, childPack_79_28, childPack_79_30, childPack_79_32, childPack_79_34, childPack_79_36, childPack_79_38]

def childReject_79 (ticket : GatePacket) : Bool :=
  let s := restore_79 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_79 : childGroups_79.flatten.map restore_79 = restart_79 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_79_0 : childPack_79_0.all childReject_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_79_2 : childPack_79_2.all childReject_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_79_4 : childPack_79_4.all childReject_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_79_6 : childPack_79_6.all childReject_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_79_8 : childPack_79_8.all childReject_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_79_10 : childPack_79_10.all childReject_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_79_12 : childPack_79_12.all childReject_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_79_14 : childPack_79_14.all childReject_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_79_16 : childPack_79_16.all childReject_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_79_18 : childPack_79_18.all childReject_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_79_20 : childPack_79_20.all childReject_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_79_22 : childPack_79_22.all childReject_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_79_24 : childPack_79_24.all childReject_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_79_26 : childPack_79_26.all childReject_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_79_28 : childPack_79_28.all childReject_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_79_30 : childPack_79_30.all childReject_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_79_32 : childPack_79_32.all childReject_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_79_34 : childPack_79_34.all childReject_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_79_36 : childPack_79_36.all childReject_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_79_38 : childPack_79_38.all childReject_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_79 : restart_79.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_79
    (fun c => !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_79 (fun _ => rfl) childGroups_79 child_frontier_79
    ⟨verified_childPack_79_0, verified_childPack_79_2, verified_childPack_79_4, verified_childPack_79_6, verified_childPack_79_8, verified_childPack_79_10, verified_childPack_79_12, verified_childPack_79_14, verified_childPack_79_16, verified_childPack_79_18, verified_childPack_79_20, verified_childPack_79_22, verified_childPack_79_24, verified_childPack_79_26, verified_childPack_79_28, verified_childPack_79_30, verified_childPack_79_32, verified_childPack_79_34, verified_childPack_79_36, verified_childPack_79_38, True.intro⟩

lemma missedGoal_79 : isGoalW target stalledParent_79.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_79 :
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard
      (8+3) stalledParent_79.1 stalledParent_79.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8
    stalledParent_79 missedGoal_79 children_done_79

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_79 : batchCompute 11 (packetGroup_15.getD 4 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_15.getD 4 (false,0,0,0)) stalledParent_79 rfl rfl parentResult_79

end PEqualNP.Lease125030FastLower.FirstOmitOne
