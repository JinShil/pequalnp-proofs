import FirstOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_20_0 : List GatePacket := [(false, 0x7c07df, 0x860820862861860, 0x8765421), (false, 0x7c07df, 0x860820862861860, 0x8765423)]
def childPack_20_2 : List GatePacket := [(false, 0x7c07df, 0x860820862861860, 0x87654231), (false, 0x1f7c001f, 0x860820862861860, 0x8765321)]
def childPack_20_4 : List GatePacket := [(false, 0x1f7c001f, 0x860820862861860, 0x8765324), (false, 0x1f7c001f, 0x860820862861860, 0x87653241)]
def childPack_20_6 : List GatePacket := [(false, 0x47c411f, 0x860820862861860, 0x865432), (false, 0x47c411f, 0x860820862861860, 0x8654321)]
def childPack_20_8 : List GatePacket := [(false, 0x107d041f, 0x860820822861860, 0x7654328), (false, 0x107d041f, 0x860820822861860, 0x76543281)]
def childPack_20_10 : List GatePacket := [(false, 0x7c07c0, 0x860820862861860, 0x876541), (false, 0x7c07c0, 0x860820862861860, 0x8765412)]
def childPack_20_12 : List GatePacket := [(false, 0x7c07c0, 0x860820862861860, 0x8765413), (false, 0x7c07c0, 0x860820862861860, 0x87654132)]
def childPack_20_14 : List GatePacket := [(false, 0x1f7c0000, 0x860820862861860, 0x876531), (false, 0x1f7c0000, 0x860820862861860, 0x8765312)]
def childPack_20_16 : List GatePacket := [(false, 0x1f7c0000, 0x860820862861860, 0x8765314), (false, 0x1f7c0000, 0x860820862861860, 0x87653142)]
def childPack_20_18 : List GatePacket := [(false, 0x47c4104, 0x860820862861860, 0x8654312), (false, 0x107d0410, 0x860820822861860, 0x7654318)]
def childPack_20_20 : List GatePacket := [(false, 0x107d0410, 0x860820822861860, 0x76543182), (false, 0x1f0007c0, 0x860820862861860, 0x8765213)]
def childPack_20_22 : List GatePacket := [(false, 0x1f0007c0, 0x860820862861860, 0x8765214), (false, 0x1f0007c0, 0x860820862861860, 0x87652143)]
def childPack_20_24 : List GatePacket := [(false, 0x10417c1, 0x860820862861860, 0x8764213), (false, 0x104107d0, 0x860820862861860, 0x7654213)]
def childPack_20_26 : List GatePacket := [(false, 0x104107d0, 0x860820822861860, 0x76542183), (false, 0x1f041041, 0x860820862861860, 0x876321)]
def childPack_20_28 : List GatePacket := [(false, 0x1f041041, 0x860820862861860, 0x8763214), (false, 0x1f410410, 0x860820822861860, 0x76532184)]
def childPack_20_30 : List GatePacket := [(false, 0x11451451, 0x860820822861860, 0x7643218), (false, 0x12492492, 0x860820822861860, 0x7543218)]
def childPack_20_32 : List GatePacket := [(false, 0x14514514, 0x860820822861860, 0x6543218), (true, 0x1f01f7c0, 0x860820862861860, 0x8765432)]
def childPack_20_34 : List GatePacket := [(true, 0x1f01f7c0, 0x860820862861860, 0x87654321), (true, 0x1f01f7df, 0x860820862861860, 0x8765431)]
def childPack_20_36 : List GatePacket := [(true, 0x1f01f7df, 0x860820862861860, 0x87654312), (true, 0x1f7df01f, 0x860820862861860, 0x8765421)]
def childPack_20_38 : List GatePacket := [(true, 0x1f7df01f, 0x860820862861860, 0x87654213), (true, 0x7df7df, 0x860820862861860, 0x8765321)]
def childPack_20_40 : List GatePacket := [(true, 0x7df7df, 0x860820862861860, 0x87653214), (true, 0xf3cf3cf, 0x860820822861860, 0x7654321)]

def restore_20 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_20.2.ws cell target lanes ticket

def childGroups_20 : List (List GatePacket) := [childPack_20_0, childPack_20_2, childPack_20_4, childPack_20_6, childPack_20_8, childPack_20_10, childPack_20_12, childPack_20_14, childPack_20_16, childPack_20_18, childPack_20_20, childPack_20_22, childPack_20_24, childPack_20_26, childPack_20_28, childPack_20_30, childPack_20_32, childPack_20_34, childPack_20_36, childPack_20_38, childPack_20_40]

def childReject_20 (ticket : GatePacket) : Bool :=
  let s := restore_20 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_20 : childGroups_20.flatten.map restore_20 = restart_20 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_20_0 : childPack_20_0.all childReject_20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_20_2 : childPack_20_2.all childReject_20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_20_4 : childPack_20_4.all childReject_20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_20_6 : childPack_20_6.all childReject_20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_20_8 : childPack_20_8.all childReject_20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_20_10 : childPack_20_10.all childReject_20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_20_12 : childPack_20_12.all childReject_20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_20_14 : childPack_20_14.all childReject_20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_20_16 : childPack_20_16.all childReject_20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_20_18 : childPack_20_18.all childReject_20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_20_20 : childPack_20_20.all childReject_20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_20_22 : childPack_20_22.all childReject_20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_20_24 : childPack_20_24.all childReject_20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_20_26 : childPack_20_26.all childReject_20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_20_28 : childPack_20_28.all childReject_20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_20_30 : childPack_20_30.all childReject_20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_20_32 : childPack_20_32.all childReject_20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_20_34 : childPack_20_34.all childReject_20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_20_36 : childPack_20_36.all childReject_20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_20_38 : childPack_20_38.all childReject_20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_20_40 : childPack_20_40.all childReject_20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_20 : restart_20.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_20
    (fun c => !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_20 (fun _ => rfl) childGroups_20 child_frontier_20
    ⟨verified_childPack_20_0, verified_childPack_20_2, verified_childPack_20_4, verified_childPack_20_6, verified_childPack_20_8, verified_childPack_20_10, verified_childPack_20_12, verified_childPack_20_14, verified_childPack_20_16, verified_childPack_20_18, verified_childPack_20_20, verified_childPack_20_22, verified_childPack_20_24, verified_childPack_20_26, verified_childPack_20_28, verified_childPack_20_30, verified_childPack_20_32, verified_childPack_20_34, verified_childPack_20_36, verified_childPack_20_38, verified_childPack_20_40, True.intro⟩

lemma missedGoal_20 : isGoalW target stalledParent_20.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_20 :
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard
      (8+3) stalledParent_20.1 stalledParent_20.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8
    stalledParent_20 missedGoal_20 children_done_20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_20 : batchCompute 11 (packetGroup_4.getD 0 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_4.getD 0 (false,0,0,0)) stalledParent_20 rfl rfl parentResult_20

end PEqualNP.Lease125030FastLower.FirstOmitOne
