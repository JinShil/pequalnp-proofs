import FirstOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_73_0 : List GatePacket := [(false, 0x1f0007df, 0x820820861861860, 0x98765421), (false, 0x1f0007df, 0x820820861861860, 0x98765423)]
def childPack_73_2 : List GatePacket := [(false, 0x1f7c07c0, 0x820820861861860, 0x98765321), (false, 0x1f7c07c0, 0x820820861861860, 0x98765324)]
def childPack_73_4 : List GatePacket := [(false, 0x1f0417c1, 0x820820861861860, 0x9876432), (false, 0x1f0417c1, 0x820820861861860, 0x98764321)]
def childPack_73_6 : List GatePacket := [(false, 0x1f0827c2, 0x820820861861860, 0x98754321), (false, 0x1f1047c4, 0x820820861861860, 0x98654321)]
def childPack_73_8 : List GatePacket := [(false, 0x1f2087c8, 0x820820861861860, 0x9765432), (false, 0x1f2087c8, 0x820820861861860, 0x97654321)]
def childPack_73_10 : List GatePacket := [(false, 0x10000400, 0x820820821861860, 0x87654321), (false, 0x1f4107d0, 0x820820861861860, 0x87654321)]
def childPack_73_12 : List GatePacket := [(true, 0x7df01f, 0x820820861861860, 0x98765432), (true, 0x1f7df01f, 0x820820861861860, 0x98765431)]
def childPack_73_14 : List GatePacket := [(true, 0x1f7df01f, 0x820820861861860, 0x987654312), (true, 0x1f7df7c0, 0x820820861861860, 0x98765421)]
def childPack_73_16 : List GatePacket := [(true, 0x1f01f7df, 0x820820861861860, 0x98765321)]

def restore_73 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_73.2.ws cell target lanes ticket

def childGroups_73 : List (List GatePacket) := [childPack_73_0, childPack_73_2, childPack_73_4, childPack_73_6, childPack_73_8, childPack_73_10, childPack_73_12, childPack_73_14, childPack_73_16]

def childReject_73 (ticket : GatePacket) : Bool :=
  let s := restore_73 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_73 : childGroups_73.flatten.map restore_73 = restart_73 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_73_0 : childPack_73_0.all childReject_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_73_2 : childPack_73_2.all childReject_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_73_4 : childPack_73_4.all childReject_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_73_6 : childPack_73_6.all childReject_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_73_8 : childPack_73_8.all childReject_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_73_10 : childPack_73_10.all childReject_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_73_12 : childPack_73_12.all childReject_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_73_14 : childPack_73_14.all childReject_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_73_16 : childPack_73_16.all childReject_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_73 : restart_73.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_73
    (fun c => !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_73 (fun _ => rfl) childGroups_73 child_frontier_73
    ⟨verified_childPack_73_0, verified_childPack_73_2, verified_childPack_73_4, verified_childPack_73_6, verified_childPack_73_8, verified_childPack_73_10, verified_childPack_73_12, verified_childPack_73_14, verified_childPack_73_16, True.intro⟩

lemma missedGoal_73 : isGoalW target stalledParent_73.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_73 :
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard
      (8+3) stalledParent_73.1 stalledParent_73.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8
    stalledParent_73 missedGoal_73 children_done_73

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_73 : batchCompute 11 (packetGroup_14.getD 3 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_14.getD 3 (false,0,0,0)) stalledParent_73 rfl rfl parentResult_73

end PEqualNP.Lease125030FastLower.FirstOmitOne
