import FirstOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_9_0 : List GatePacket := [(false, 0x10417df, 0x8208208a1861860, 0x87654231), (false, 0x17c17c1, 0x8208208a1861860, 0x876532)]
def childPack_9_2 : List GatePacket := [(false, 0x17c17c1, 0x8208208a1861860, 0x8765321), (false, 0x17c17c1, 0x8208208a1861860, 0x8765324)]
def childPack_9_4 : List GatePacket := [(false, 0x17c17c1, 0x8208208a1861860, 0x87653241), (false, 0x1f0417c1, 0x8208208a1861860, 0x8764321)]
def childPack_9_6 : List GatePacket := [(false, 0x1f0417c1, 0x8208208a1861860, 0x87643251), (false, 0x92497c9, 0x8208208a1861860, 0x7654321)]
def childPack_9_8 : List GatePacket := [(false, 0x1f0007c0, 0x8208208a1861860, 0x8764312), (false, 0x1f0007c0, 0x8208208a1861860, 0x8764315)]
def childPack_9_10 : List GatePacket := [(false, 0x1f0007c0, 0x8208208a1861860, 0x87643152), (false, 0x82087c8, 0x8208208a1861860, 0x765431)]
def childPack_9_12 : List GatePacket := [(false, 0x82087c8, 0x8208208a1861860, 0x7654312), (false, 0x1f00001f, 0x8208208a1861860, 0x8764213)]
def childPack_9_14 : List GatePacket := [(false, 0x1f00001f, 0x8208208a1861860, 0x8764215), (false, 0x1f00001f, 0x8208208a1861860, 0x87642153)]
def childPack_9_16 : List GatePacket := [(false, 0x410411f, 0x8208208a1861860, 0x865421), (false, 0x410411f, 0x8208208a1861860, 0x8654213)]
def childPack_9_18 : List GatePacket := [(false, 0x820821f, 0x8208208a1861860, 0x765421), (false, 0x820821f, 0x8208208a1861860, 0x7654213)]
def childPack_9_20 : List GatePacket := [(false, 0x1f7c0000, 0x8208208a1861860, 0x8763214), (false, 0x1f7c0000, 0x8208208a1861860, 0x8763215)]
def childPack_9_22 : List GatePacket := [(false, 0x1f7c0000, 0x8208208a1861860, 0x87632154), (false, 0x27c2082, 0x8208208a1861860, 0x875321)]
def childPack_9_24 : List GatePacket := [(false, 0x27c2082, 0x8208208a1861860, 0x8753214), (false, 0x1f082082, 0x8208208a1861860, 0x8743215)]
def childPack_9_26 : List GatePacket := [(false, 0x1f104104, 0x8208208a1861860, 0x8643215), (true, 0x1e79e01e, 0x8208208a1861860, 0x8765432)]
def childPack_9_28 : List GatePacket := [(true, 0x1e79e01e, 0x8208208a1861860, 0x87654321), (true, 0x1f7df01f, 0x8208208a1861860, 0x8765431)]
def childPack_9_30 : List GatePacket := [(true, 0x1f7df01f, 0x8208208a1861860, 0x87654312), (true, 0x1f7df7c0, 0x8208208a1861860, 0x8765421)]
def childPack_9_32 : List GatePacket := [(true, 0x1f7df7c0, 0x8208208a1861860, 0x87654213), (true, 0x1f01f7df, 0x8208208a1861860, 0x8765321)]
def childPack_9_34 : List GatePacket := [(true, 0x1f01f7df, 0x8208208a1861860, 0x87653214)]

def restore_9 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_9.2.ws cell target lanes ticket

def childGroups_9 : List (List GatePacket) := [childPack_9_0, childPack_9_2, childPack_9_4, childPack_9_6, childPack_9_8, childPack_9_10, childPack_9_12, childPack_9_14, childPack_9_16, childPack_9_18, childPack_9_20, childPack_9_22, childPack_9_24, childPack_9_26, childPack_9_28, childPack_9_30, childPack_9_32, childPack_9_34]

def childReject_9 (ticket : GatePacket) : Bool :=
  let s := restore_9 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_9 : childGroups_9.flatten.map restore_9 = restart_9 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_9_0 : childPack_9_0.all childReject_9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_9_2 : childPack_9_2.all childReject_9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_9_4 : childPack_9_4.all childReject_9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_9_6 : childPack_9_6.all childReject_9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_9_8 : childPack_9_8.all childReject_9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_9_10 : childPack_9_10.all childReject_9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_9_12 : childPack_9_12.all childReject_9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_9_14 : childPack_9_14.all childReject_9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_9_16 : childPack_9_16.all childReject_9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_9_18 : childPack_9_18.all childReject_9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_9_20 : childPack_9_20.all childReject_9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_9_22 : childPack_9_22.all childReject_9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_9_24 : childPack_9_24.all childReject_9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_9_26 : childPack_9_26.all childReject_9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_9_28 : childPack_9_28.all childReject_9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_9_30 : childPack_9_30.all childReject_9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_9_32 : childPack_9_32.all childReject_9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_9_34 : childPack_9_34.all childReject_9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_9 : restart_9.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_9
    (fun c => !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_9 (fun _ => rfl) childGroups_9 child_frontier_9
    ⟨verified_childPack_9_0, verified_childPack_9_2, verified_childPack_9_4, verified_childPack_9_6, verified_childPack_9_8, verified_childPack_9_10, verified_childPack_9_12, verified_childPack_9_14, verified_childPack_9_16, verified_childPack_9_18, verified_childPack_9_20, verified_childPack_9_22, verified_childPack_9_24, verified_childPack_9_26, verified_childPack_9_28, verified_childPack_9_30, verified_childPack_9_32, verified_childPack_9_34, True.intro⟩

lemma missedGoal_9 : isGoalW target stalledParent_9.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_9 :
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard
      (8+3) stalledParent_9.1 stalledParent_9.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8
    stalledParent_9 missedGoal_9 children_done_9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_9 : batchCompute 11 (packetGroup_1.getD 4 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_1.getD 4 (false,0,0,0)) stalledParent_9 rfl rfl parentResult_9

end PEqualNP.Lease125030FastLower.FirstOmitOne
