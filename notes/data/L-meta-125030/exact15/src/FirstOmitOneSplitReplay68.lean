import FirstOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_68_0 : List GatePacket := [(false, 0x7d0, 0x820820821861860, 0x9876542), (false, 0x7d0, 0x820820821861860, 0x98765423)]
def childPack_68_2 : List GatePacket := [(false, 0x7c0010, 0x820820821861860, 0x9876532), (false, 0x7c0010, 0x820820821861860, 0x98765324)]
def childPack_68_4 : List GatePacket := [(false, 0x1f000010, 0x820820821861860, 0x9876432), (false, 0x1f000010, 0x820820821861860, 0x98764325)]
def childPack_68_6 : List GatePacket := [(false, 0x4104114, 0x820820821861860, 0x9765432), (false, 0x8208218, 0x820820821861860, 0x8765432)]
def childPack_68_8 : List GatePacket := [(false, 0x7df, 0x820820821861860, 0x98765412), (false, 0x7df, 0x820820821861860, 0x98765413)]
def childPack_68_10 : List GatePacket := [(false, 0x7c001f, 0x820820821861860, 0x98765312), (false, 0x7c001f, 0x820820821861860, 0x98765314)]
def childPack_68_12 : List GatePacket := [(false, 0x1f00001f, 0x820820821861860, 0x98764312), (false, 0x1f00001f, 0x820820821861860, 0x98764315)]
def childPack_68_14 : List GatePacket := [(false, 0x104105f, 0x820820821861860, 0x98754312), (false, 0x208209f, 0x820820821861860, 0x98654312)]
def childPack_68_16 : List GatePacket := [(false, 0x410411f, 0x820820821861860, 0x9765431), (false, 0x410411f, 0x820820821861860, 0x97654312)]
def childPack_68_18 : List GatePacket := [(false, 0x820821f, 0x820820821861860, 0x8765431), (false, 0x820821f, 0x820820821861860, 0x87654312)]
def childPack_68_20 : List GatePacket := [(false, 0x7c07c0, 0x820820821861860, 0x98765213), (false, 0x7c07c0, 0x820820821861860, 0x98765214)]
def childPack_68_22 : List GatePacket := [(false, 0x1f0007c0, 0x820820821861860, 0x98764213), (false, 0x1f0007c0, 0x820820821861860, 0x98764215)]
def childPack_68_24 : List GatePacket := [(false, 0x10417c1, 0x820820821861860, 0x98754213), (false, 0x82087c8, 0x820820821861860, 0x87654213)]
def childPack_68_26 : List GatePacket := [(false, 0x1f7c0000, 0x820820821861860, 0x98763214), (false, 0x1f7c0000, 0x820820821861860, 0x98763215)]
def childPack_68_28 : List GatePacket := [(false, 0x17c1041, 0x820820821861860, 0x9875321), (false, 0x17c1041, 0x820820821861860, 0x98753214)]
def childPack_68_30 : List GatePacket := [(false, 0x27c2082, 0x820820821861860, 0x9865321), (false, 0x27c2082, 0x820820821861860, 0x98653214)]
def childPack_68_32 : List GatePacket := [(false, 0x1f082082, 0x820820821861860, 0x98643215), (false, 0x1f104104, 0x820820821861860, 0x97643215)]
def childPack_68_34 : List GatePacket := [(true, 0x1f7df7c0, 0x820820821861860, 0x98765431), (true, 0x1f7df01f, 0x820820821861860, 0x98765421)]
def childPack_68_36 : List GatePacket := [(true, 0x1f01f7df, 0x820820821861860, 0x98765321), (true, 0x7df7df, 0x820820821861860, 0x98764321)]

def restore_68 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_68.2.ws cell target lanes ticket

def childGroups_68 : List (List GatePacket) := [childPack_68_0, childPack_68_2, childPack_68_4, childPack_68_6, childPack_68_8, childPack_68_10, childPack_68_12, childPack_68_14, childPack_68_16, childPack_68_18, childPack_68_20, childPack_68_22, childPack_68_24, childPack_68_26, childPack_68_28, childPack_68_30, childPack_68_32, childPack_68_34, childPack_68_36]

def childReject_68 (ticket : GatePacket) : Bool :=
  let s := restore_68 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_68 : childGroups_68.flatten.map restore_68 = restart_68 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_0 : childPack_68_0.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_2 : childPack_68_2.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_4 : childPack_68_4.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_6 : childPack_68_6.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_8 : childPack_68_8.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_10 : childPack_68_10.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_12 : childPack_68_12.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_14 : childPack_68_14.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_16 : childPack_68_16.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_18 : childPack_68_18.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_20 : childPack_68_20.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_22 : childPack_68_22.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_24 : childPack_68_24.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_26 : childPack_68_26.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_28 : childPack_68_28.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_30 : childPack_68_30.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_32 : childPack_68_32.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_34 : childPack_68_34.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_36 : childPack_68_36.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_68 : restart_68.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_68
    (fun c => !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_68 (fun _ => rfl) childGroups_68 child_frontier_68
    ⟨verified_childPack_68_0, verified_childPack_68_2, verified_childPack_68_4, verified_childPack_68_6, verified_childPack_68_8, verified_childPack_68_10, verified_childPack_68_12, verified_childPack_68_14, verified_childPack_68_16, verified_childPack_68_18, verified_childPack_68_20, verified_childPack_68_22, verified_childPack_68_24, verified_childPack_68_26, verified_childPack_68_28, verified_childPack_68_30, verified_childPack_68_32, verified_childPack_68_34, verified_childPack_68_36, True.intro⟩

lemma missedGoal_68 : isGoalW target stalledParent_68.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_68 :
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard
      (8+3) stalledParent_68.1 stalledParent_68.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8
    stalledParent_68 missedGoal_68 children_done_68

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_68 : batchCompute 11 (packetGroup_13.getD 3 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_13.getD 3 (false,0,0,0)) stalledParent_68 rfl rfl parentResult_68

end PEqualNP.Lease125030FastLower.FirstOmitOne
