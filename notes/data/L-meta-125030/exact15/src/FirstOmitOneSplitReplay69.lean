import FirstOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_69_0 : List GatePacket := [(false, 0x104107df, 0x820820861861860, 0x8765432), (false, 0x104107df, 0x820820861861860, 0x87654321)]
def childPack_69_2 : List GatePacket := [(false, 0x107d041f, 0x820820861861860, 0x8765421), (false, 0x107d041f, 0x820820861861860, 0x8765423)]
def childPack_69_4 : List GatePacket := [(false, 0x107d041f, 0x820820861861860, 0x87654231), (false, 0x1f41041f, 0x820820861861860, 0x8765324)]
def childPack_69_6 : List GatePacket := [(false, 0x1f41041f, 0x820820861861860, 0x87653241), (false, 0x1451451f, 0x820820861861860, 0x8654321)]
def childPack_69_8 : List GatePacket := [(false, 0x1861861f, 0x820820861861860, 0x7654321), (false, 0x1f0007c0, 0x820820861861860, 0x8765312)]
def childPack_69_10 : List GatePacket := [(false, 0x1f0007c0, 0x820820861861860, 0x8765314), (false, 0x1f0007c0, 0x820820861861860, 0x87653142)]
def childPack_69_12 : List GatePacket := [(false, 0x1f7c0000, 0x820820861861860, 0x8765213), (false, 0x1f7c0000, 0x820820861861860, 0x8765214)]
def childPack_69_14 : List GatePacket := [(false, 0x1f7c0000, 0x820820861861860, 0x87652143), (false, 0x1f041041, 0x820820861861860, 0x876321)]
def childPack_69_16 : List GatePacket := [(false, 0x1f041041, 0x820820861861860, 0x8763214), (false, 0x1f082082, 0x820820861861860, 0x8753214)]
def childPack_69_18 : List GatePacket := [(false, 0x1f104104, 0x820820861861860, 0x8653214), (false, 0x1f208208, 0x820820861861860, 0x7653214)]
def childPack_69_20 : List GatePacket := [(true, 0xf3cf3c0, 0x820820861861860, 0x8765432), (true, 0xf3cf3c0, 0x820820861861860, 0x87654321)]
def childPack_69_22 : List GatePacket := [(true, 0x1f7df01f, 0x820820861861860, 0x8765431), (true, 0x1f7df01f, 0x820820861861860, 0x87654312)]
def childPack_69_24 : List GatePacket := [(true, 0x1f01f7df, 0x820820861861860, 0x8765421), (true, 0x1f01f7df, 0x820820861861860, 0x87654213)]

def restore_69 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_69.2.ws cell target lanes ticket

def childGroups_69 : List (List GatePacket) := [childPack_69_0, childPack_69_2, childPack_69_4, childPack_69_6, childPack_69_8, childPack_69_10, childPack_69_12, childPack_69_14, childPack_69_16, childPack_69_18, childPack_69_20, childPack_69_22, childPack_69_24]

def childReject_69 (ticket : GatePacket) : Bool :=
  let s := restore_69 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_69 : childGroups_69.flatten.map restore_69 = restart_69 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_69_0 : childPack_69_0.all childReject_69 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_69_2 : childPack_69_2.all childReject_69 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_69_4 : childPack_69_4.all childReject_69 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_69_6 : childPack_69_6.all childReject_69 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_69_8 : childPack_69_8.all childReject_69 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_69_10 : childPack_69_10.all childReject_69 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_69_12 : childPack_69_12.all childReject_69 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_69_14 : childPack_69_14.all childReject_69 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_69_16 : childPack_69_16.all childReject_69 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_69_18 : childPack_69_18.all childReject_69 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_69_20 : childPack_69_20.all childReject_69 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_69_22 : childPack_69_22.all childReject_69 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_69_24 : childPack_69_24.all childReject_69 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_69 : restart_69.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_69
    (fun c => !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_69 (fun _ => rfl) childGroups_69 child_frontier_69
    ⟨verified_childPack_69_0, verified_childPack_69_2, verified_childPack_69_4, verified_childPack_69_6, verified_childPack_69_8, verified_childPack_69_10, verified_childPack_69_12, verified_childPack_69_14, verified_childPack_69_16, verified_childPack_69_18, verified_childPack_69_20, verified_childPack_69_22, verified_childPack_69_24, True.intro⟩

lemma missedGoal_69 : isGoalW target stalledParent_69.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_69 :
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard
      (8+3) stalledParent_69.1 stalledParent_69.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8
    stalledParent_69 missedGoal_69 children_done_69

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_69 : batchCompute 11 (packetGroup_13.getD 4 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_13.getD 4 (false,0,0,0)) stalledParent_69 rfl rfl parentResult_69

end PEqualNP.Lease125030FastLower.FirstOmitOne
