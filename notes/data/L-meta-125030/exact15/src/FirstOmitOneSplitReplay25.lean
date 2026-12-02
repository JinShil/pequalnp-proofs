import FirstOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_25_0 : List GatePacket := [(false, 0x41047df, 0x860820862861860, 0x765431), (false, 0x41047df, 0x860820862861860, 0x7654321)]
def childPack_25_2 : List GatePacket := [(false, 0x47c411f, 0x860820862861860, 0x765423), (false, 0x47c411f, 0x860820862861860, 0x7654231)]
def childPack_25_4 : List GatePacket := [(false, 0x1f10411f, 0x860820862861860, 0x7653241), (false, 0x1451451f, 0x860820862861860, 0x654321)]
def childPack_25_6 : List GatePacket := [(false, 0x1451451f, 0x860820822861860, 0x654327), (false, 0x1451451f, 0x860820822861860, 0x6543271)]
def childPack_25_8 : List GatePacket := [(false, 0x1f0007c0, 0x860820862861860, 0x765312), (false, 0x1f0007c0, 0x860820862861860, 0x765314)]
def childPack_25_10 : List GatePacket := [(false, 0x1f0007c0, 0x860820862861860, 0x7653142), (false, 0x104107d0, 0x860820862861860, 0x654312)]
def childPack_25_12 : List GatePacket := [(false, 0x104107d0, 0x860820822861860, 0x6543172), (false, 0x1f7c0000, 0x860820862861860, 0x765213)]
def childPack_25_14 : List GatePacket := [(false, 0x1f7c0000, 0x860820862861860, 0x765214), (false, 0x1f7c0000, 0x860820862861860, 0x7652143)]
def childPack_25_16 : List GatePacket := [(false, 0x107d0410, 0x860820822861860, 0x654217), (false, 0x107d0410, 0x860820822861860, 0x6542173)]
def childPack_25_18 : List GatePacket := [(false, 0x1f041041, 0x860820862861860, 0x76321), (false, 0x1f041041, 0x860820862861860, 0x763214)]
def childPack_25_20 : List GatePacket := [(false, 0x1f410410, 0x860820822861860, 0x6532174), (false, 0x11451451, 0x860820822861860, 0x643217)]
def childPack_25_22 : List GatePacket := [(false, 0x12492492, 0x860820822861860, 0x543217), (true, 0x1b6db6c0, 0x860820862861860, 0x765432)]
def childPack_25_24 : List GatePacket := [(true, 0x1b6db6c0, 0x860820862861860, 0x7654321), (true, 0x1f7df01f, 0x860820862861860, 0x765431)]
def childPack_25_26 : List GatePacket := [(true, 0x1f7df01f, 0x860820862861860, 0x7654312), (true, 0x1f01f7df, 0x860820862861860, 0x765421)]
def childPack_25_28 : List GatePacket := [(true, 0x1f01f7df, 0x860820862861860, 0x7654213), (true, 0xf3cf3cf, 0x860820822861860, 0x654321)]

def restore_25 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_25.2.ws cell target lanes ticket

def childGroups_25 : List (List GatePacket) := [childPack_25_0, childPack_25_2, childPack_25_4, childPack_25_6, childPack_25_8, childPack_25_10, childPack_25_12, childPack_25_14, childPack_25_16, childPack_25_18, childPack_25_20, childPack_25_22, childPack_25_24, childPack_25_26, childPack_25_28]

def childReject_25 (ticket : GatePacket) : Bool :=
  let s := restore_25 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_25 : childGroups_25.flatten.map restore_25 = restart_25 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_25_0 : childPack_25_0.all childReject_25 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_25_2 : childPack_25_2.all childReject_25 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_25_4 : childPack_25_4.all childReject_25 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_25_6 : childPack_25_6.all childReject_25 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_25_8 : childPack_25_8.all childReject_25 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_25_10 : childPack_25_10.all childReject_25 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_25_12 : childPack_25_12.all childReject_25 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_25_14 : childPack_25_14.all childReject_25 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_25_16 : childPack_25_16.all childReject_25 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_25_18 : childPack_25_18.all childReject_25 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_25_20 : childPack_25_20.all childReject_25 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_25_22 : childPack_25_22.all childReject_25 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_25_24 : childPack_25_24.all childReject_25 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_25_26 : childPack_25_26.all childReject_25 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_25_28 : childPack_25_28.all childReject_25 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_25 : restart_25.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_25
    (fun c => !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_25 (fun _ => rfl) childGroups_25 child_frontier_25
    ⟨verified_childPack_25_0, verified_childPack_25_2, verified_childPack_25_4, verified_childPack_25_6, verified_childPack_25_8, verified_childPack_25_10, verified_childPack_25_12, verified_childPack_25_14, verified_childPack_25_16, verified_childPack_25_18, verified_childPack_25_20, verified_childPack_25_22, verified_childPack_25_24, verified_childPack_25_26, verified_childPack_25_28, True.intro⟩

lemma missedGoal_25 : isGoalW target stalledParent_25.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_25 :
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard
      (8+3) stalledParent_25.1 stalledParent_25.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8
    stalledParent_25 missedGoal_25 children_done_25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_25 : batchCompute 11 (packetGroup_5.getD 0 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_5.getD 0 (false,0,0,0)) stalledParent_25 rfl rfl parentResult_25

end PEqualNP.Lease125030FastLower.FirstOmitOne
