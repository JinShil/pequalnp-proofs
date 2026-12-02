import FirstOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_64_0 : List GatePacket := [(false, 0x7c07df, 0x820820861861860, 0x98765421), (false, 0x7c07df, 0x820820861861860, 0x98765423)]
def childPack_64_2 : List GatePacket := [(false, 0x1f7c001f, 0x820820861861860, 0x98765321), (false, 0x1f7c001f, 0x820820861861860, 0x98765324)]
def childPack_64_4 : List GatePacket := [(false, 0x17c105f, 0x820820861861860, 0x9876432), (false, 0x17c105f, 0x820820861861860, 0x98764321)]
def childPack_64_6 : List GatePacket := [(false, 0x27c209f, 0x820820861861860, 0x9875432), (false, 0x27c209f, 0x820820861861860, 0x98754321)]
def childPack_64_8 : List GatePacket := [(false, 0x47c411f, 0x820820861861860, 0x98654321), (false, 0x87c821f, 0x820820861861860, 0x97654321)]
def childPack_64_10 : List GatePacket := [(false, 0x400010, 0x820820821861860, 0x87654321), (false, 0x107d041f, 0x820820861861860, 0x8765432)]
def childPack_64_12 : List GatePacket := [(false, 0x107d041f, 0x820820861861860, 0x87654321), (false, 0x107d041f, 0x820820821861860, 0x87654329)]
def childPack_64_14 : List GatePacket := [(false, 0x1f00001f, 0x820820861861860, 0x9876531), (false, 0x1f00001f, 0x820820861861860, 0x98765312)]
def childPack_64_16 : List GatePacket := [(false, 0x1f00001f, 0x820820861861860, 0x98765314), (false, 0x1f00001f, 0x820820861861860, 0x987653142)]
def childPack_64_18 : List GatePacket := [(false, 0x104105f, 0x820820861861860, 0x98764312), (false, 0x208209f, 0x820820861861860, 0x98754312)]
def childPack_64_20 : List GatePacket := [(false, 0x410411f, 0x820820861861860, 0x98654312), (false, 0x820821f, 0x820820861861860, 0x97654312)]
def childPack_64_22 : List GatePacket := [(false, 0x1041041f, 0x820820861861860, 0x8765431), (false, 0x1041041f, 0x820820861861860, 0x87654312)]
def childPack_64_24 : List GatePacket := [(false, 0x1041041f, 0x820820821861860, 0x87654319), (false, 0x1041041f, 0x820820821861860, 0x876543192)]
def childPack_64_26 : List GatePacket := [(false, 0x1f0007c0, 0x820820861861860, 0x98765213), (false, 0x1f0007c0, 0x820820861861860, 0x98765214)]
def childPack_64_28 : List GatePacket := [(false, 0x10417c1, 0x820820861861860, 0x98764213), (false, 0x20827c2, 0x820820861861860, 0x9875421)]
def childPack_64_30 : List GatePacket := [(false, 0x20827c2, 0x820820861861860, 0x98754213), (false, 0x41047c4, 0x820820861861860, 0x9865421)]
def childPack_64_32 : List GatePacket := [(false, 0x41047c4, 0x820820861861860, 0x98654213), (false, 0x82087c8, 0x820820861861860, 0x97654213)]
def childPack_64_34 : List GatePacket := [(false, 0x104107d0, 0x820820861861860, 0x87654213), (false, 0x1f041041, 0x820820861861860, 0x9876321)]
def childPack_64_36 : List GatePacket := [(false, 0x1f041041, 0x820820861861860, 0x98763214), (false, 0x1f082082, 0x820820861861860, 0x98753214)]
def childPack_64_38 : List GatePacket := [(false, 0x1f104104, 0x820820861861860, 0x98653214), (false, 0x1f208208, 0x820820861861860, 0x9765321)]
def childPack_64_40 : List GatePacket := [(false, 0x1f208208, 0x820820861861860, 0x97653214), (false, 0x10000000, 0x820820821861860, 0x87653214)]
def childPack_64_42 : List GatePacket := [(false, 0x1f410410, 0x820820861861860, 0x87653214), (false, 0x11451451, 0x820820821861860, 0x87643219)]
def childPack_64_44 : List GatePacket := [(false, 0x12492492, 0x820820821861860, 0x87543219), (false, 0x14514514, 0x820820821861860, 0x86543219)]
def childPack_64_46 : List GatePacket := [(false, 0x18618618, 0x820820821861860, 0x76543219), (true, 0x1f01f7c0, 0x820820861861860, 0x98765432)]
def childPack_64_48 : List GatePacket := [(true, 0x1f7df7c0, 0x820820861861860, 0x98765431), (true, 0x1f7df7c0, 0x820820861861860, 0x987654312)]
def childPack_64_50 : List GatePacket := [(true, 0x1f7df01f, 0x820820861861860, 0x98765421), (true, 0x7df7df, 0x820820861861860, 0x98765321)]
def childPack_64_52 : List GatePacket := [(true, 0xf3cf3cf, 0x820820821861860, 0x87654321)]

def restore_64 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_64.2.ws cell target lanes ticket

def childGroups_64 : List (List GatePacket) := [childPack_64_0, childPack_64_2, childPack_64_4, childPack_64_6, childPack_64_8, childPack_64_10, childPack_64_12, childPack_64_14, childPack_64_16, childPack_64_18, childPack_64_20, childPack_64_22, childPack_64_24, childPack_64_26, childPack_64_28, childPack_64_30, childPack_64_32, childPack_64_34, childPack_64_36, childPack_64_38, childPack_64_40, childPack_64_42, childPack_64_44, childPack_64_46, childPack_64_48, childPack_64_50, childPack_64_52]

def childReject_64 (ticket : GatePacket) : Bool :=
  let s := restore_64 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_64 : childGroups_64.flatten.map restore_64 = restart_64 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_64_0 : childPack_64_0.all childReject_64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_64_2 : childPack_64_2.all childReject_64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_64_4 : childPack_64_4.all childReject_64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_64_6 : childPack_64_6.all childReject_64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_64_8 : childPack_64_8.all childReject_64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_64_10 : childPack_64_10.all childReject_64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_64_12 : childPack_64_12.all childReject_64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_64_14 : childPack_64_14.all childReject_64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_64_16 : childPack_64_16.all childReject_64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_64_18 : childPack_64_18.all childReject_64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_64_20 : childPack_64_20.all childReject_64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_64_22 : childPack_64_22.all childReject_64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_64_24 : childPack_64_24.all childReject_64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_64_26 : childPack_64_26.all childReject_64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_64_28 : childPack_64_28.all childReject_64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_64_30 : childPack_64_30.all childReject_64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_64_32 : childPack_64_32.all childReject_64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_64_34 : childPack_64_34.all childReject_64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_64_36 : childPack_64_36.all childReject_64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_64_38 : childPack_64_38.all childReject_64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_64_40 : childPack_64_40.all childReject_64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_64_42 : childPack_64_42.all childReject_64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_64_44 : childPack_64_44.all childReject_64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_64_46 : childPack_64_46.all childReject_64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_64_48 : childPack_64_48.all childReject_64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_64_50 : childPack_64_50.all childReject_64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_64_52 : childPack_64_52.all childReject_64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_64 : restart_64.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_64
    (fun c => !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_64 (fun _ => rfl) childGroups_64 child_frontier_64
    ⟨verified_childPack_64_0, verified_childPack_64_2, verified_childPack_64_4, verified_childPack_64_6, verified_childPack_64_8, verified_childPack_64_10, verified_childPack_64_12, verified_childPack_64_14, verified_childPack_64_16, verified_childPack_64_18, verified_childPack_64_20, verified_childPack_64_22, verified_childPack_64_24, verified_childPack_64_26, verified_childPack_64_28, verified_childPack_64_30, verified_childPack_64_32, verified_childPack_64_34, verified_childPack_64_36, verified_childPack_64_38, verified_childPack_64_40, verified_childPack_64_42, verified_childPack_64_44, verified_childPack_64_46, verified_childPack_64_48, verified_childPack_64_50, verified_childPack_64_52, True.intro⟩

lemma missedGoal_64 : isGoalW target stalledParent_64.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_64 :
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard
      (8+3) stalledParent_64.1 stalledParent_64.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8
    stalledParent_64 missedGoal_64 children_done_64

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_64 : batchCompute 11 (packetGroup_12.getD 4 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_12.getD 4 (false,0,0,0)) stalledParent_64 rfl rfl parentResult_64

end PEqualNP.Lease125030FastLower.FirstOmitOne
