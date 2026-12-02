import FirstOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_33_0 : List GatePacket := [(false, 0x7c07df, 0x860820862861860, 0x9876532), (false, 0x7c07df, 0x860820862861860, 0x98765321)]
def childPack_33_2 : List GatePacket := [(false, 0x7c07df, 0x860820862861860, 0x98765324), (false, 0x1f7c07c0, 0x860820862861860, 0x9876432)]
def childPack_33_4 : List GatePacket := [(false, 0x1f7c07c0, 0x860820862861860, 0x98764321), (false, 0x1f7c07c0, 0x860820862861860, 0x98764325)]
def childPack_33_6 : List GatePacket := [(false, 0x107d07d0, 0x860820822861860, 0x87654329), (false, 0x1f0007c0, 0x860820862861860, 0x9876431)]
def childPack_33_8 : List GatePacket := [(false, 0x1f0007c0, 0x860820862861860, 0x98764312), (false, 0x1f0007c0, 0x860820862861860, 0x98764315)]
def childPack_33_10 : List GatePacket := [(false, 0x10417c1, 0x860820862861860, 0x9875431), (false, 0x10417c1, 0x860820862861860, 0x98754312)]
def childPack_33_12 : List GatePacket := [(false, 0x104107d0, 0x860820862861860, 0x8765431), (false, 0x104107d0, 0x860820862861860, 0x87654312)]
def childPack_33_14 : List GatePacket := [(false, 0x104107d0, 0x860820822861860, 0x87654319), (false, 0x1f7c0000, 0x860820862861860, 0x9876421)]
def childPack_33_16 : List GatePacket := [(false, 0x1f7c0000, 0x860820862861860, 0x98764213), (false, 0x1f7c0000, 0x860820862861860, 0x98764215)]
def childPack_33_18 : List GatePacket := [(false, 0x47c4104, 0x860820862861860, 0x9765421), (false, 0x47c4104, 0x860820862861860, 0x97654213)]
def childPack_33_20 : List GatePacket := [(false, 0x107d0410, 0x860820822861860, 0x87654219), (false, 0x1f00001f, 0x860820862861860, 0x98763214)]
def childPack_33_22 : List GatePacket := [(false, 0x1f00001f, 0x860820862861860, 0x98763215), (false, 0x410411f, 0x860820862861860, 0x9765321)]
def childPack_33_24 : List GatePacket := [(false, 0x410411f, 0x860820862861860, 0x97653214), (false, 0x1041041f, 0x860820862861860, 0x8765321)]
def childPack_33_26 : List GatePacket := [(false, 0x1041041f, 0x860820862861860, 0x87653214), (false, 0x1041041f, 0x860820822861860, 0x87653219)]
def childPack_33_28 : List GatePacket := [(false, 0x1f041041, 0x860820862861860, 0x9874321), (false, 0x1f041041, 0x860820862861860, 0x98743215)]
def childPack_33_30 : List GatePacket := [(false, 0x11451451, 0x860820822861860, 0x87543219), (false, 0x12492492, 0x860820822861860, 0x86543219)]
def childPack_33_32 : List GatePacket := [(false, 0x14514514, 0x860820822861860, 0x76543219), (true, 0x1f01f01f, 0x860820862861860, 0x98765432)]
def childPack_33_34 : List GatePacket := [(true, 0x1f7df01f, 0x860820862861860, 0x98765431), (true, 0x1f01f7df, 0x860820862861860, 0x98765421)]
def childPack_33_36 : List GatePacket := [(true, 0x1f7df7c0, 0x860820862861860, 0x98765321), (true, 0x7df7df, 0x860820862861860, 0x98764321)]
def childPack_33_38 : List GatePacket := [(true, 0xf3cf3cf, 0x860820822861860, 0x87654321)]

def restore_33 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_33.2.ws cell target lanes ticket

def childGroups_33 : List (List GatePacket) := [childPack_33_0, childPack_33_2, childPack_33_4, childPack_33_6, childPack_33_8, childPack_33_10, childPack_33_12, childPack_33_14, childPack_33_16, childPack_33_18, childPack_33_20, childPack_33_22, childPack_33_24, childPack_33_26, childPack_33_28, childPack_33_30, childPack_33_32, childPack_33_34, childPack_33_36, childPack_33_38]

def childReject_33 (ticket : GatePacket) : Bool :=
  let s := restore_33 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_33 : childGroups_33.flatten.map restore_33 = restart_33 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_33_0 : childPack_33_0.all childReject_33 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_33_2 : childPack_33_2.all childReject_33 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_33_4 : childPack_33_4.all childReject_33 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_33_6 : childPack_33_6.all childReject_33 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_33_8 : childPack_33_8.all childReject_33 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_33_10 : childPack_33_10.all childReject_33 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_33_12 : childPack_33_12.all childReject_33 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_33_14 : childPack_33_14.all childReject_33 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_33_16 : childPack_33_16.all childReject_33 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_33_18 : childPack_33_18.all childReject_33 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_33_20 : childPack_33_20.all childReject_33 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_33_22 : childPack_33_22.all childReject_33 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_33_24 : childPack_33_24.all childReject_33 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_33_26 : childPack_33_26.all childReject_33 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_33_28 : childPack_33_28.all childReject_33 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_33_30 : childPack_33_30.all childReject_33 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_33_32 : childPack_33_32.all childReject_33 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_33_34 : childPack_33_34.all childReject_33 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_33_36 : childPack_33_36.all childReject_33 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_33_38 : childPack_33_38.all childReject_33 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_33 : restart_33.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_33
    (fun c => !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_33 (fun _ => rfl) childGroups_33 child_frontier_33
    ⟨verified_childPack_33_0, verified_childPack_33_2, verified_childPack_33_4, verified_childPack_33_6, verified_childPack_33_8, verified_childPack_33_10, verified_childPack_33_12, verified_childPack_33_14, verified_childPack_33_16, verified_childPack_33_18, verified_childPack_33_20, verified_childPack_33_22, verified_childPack_33_24, verified_childPack_33_26, verified_childPack_33_28, verified_childPack_33_30, verified_childPack_33_32, verified_childPack_33_34, verified_childPack_33_36, verified_childPack_33_38, True.intro⟩

lemma missedGoal_33 : isGoalW target stalledParent_33.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_33 :
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard
      (8+3) stalledParent_33.1 stalledParent_33.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8
    stalledParent_33 missedGoal_33 children_done_33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_33 : batchCompute 11 (packetGroup_6.getD 3 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_6.getD 3 (false,0,0,0)) stalledParent_33 rfl rfl parentResult_33

end PEqualNP.Lease125030FastLower.FirstOmitOne
