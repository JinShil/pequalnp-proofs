import FirstOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_37_0 : List GatePacket := [(false, 0x10417df, 0x860820862861860, 0x87654231), (false, 0x17c17c1, 0x860820862861860, 0x8765321)]
def childPack_37_2 : List GatePacket := [(false, 0x17c17c1, 0x860820862861860, 0x87653241), (false, 0x1f0417c1, 0x860820862861860, 0x876432)]
def childPack_37_4 : List GatePacket := [(false, 0x1f0417c1, 0x860820862861860, 0x8764321), (false, 0x1f0417c1, 0x860820862861860, 0x8764325)]
def childPack_37_6 : List GatePacket := [(false, 0x1f0417c1, 0x860820862861860, 0x87643251), (false, 0x114517d1, 0x860820862861860, 0x7654321)]
def childPack_37_8 : List GatePacket := [(false, 0x114517d1, 0x860820822861860, 0x7654328), (false, 0x114517d1, 0x860820822861860, 0x76543281)]
def childPack_37_10 : List GatePacket := [(false, 0x1f0007c0, 0x860820862861860, 0x8764312), (false, 0x1f0007c0, 0x860820862861860, 0x8764315)]
def childPack_37_12 : List GatePacket := [(false, 0x1f0007c0, 0x860820862861860, 0x87643152), (false, 0x104107d0, 0x860820862861860, 0x765431)]
def childPack_37_14 : List GatePacket := [(false, 0x104107d0, 0x860820862861860, 0x7654312), (false, 0x104107d0, 0x860820822861860, 0x7654318)]
def childPack_37_16 : List GatePacket := [(false, 0x104107d0, 0x860820822861860, 0x76543182), (false, 0x1f00001f, 0x860820862861860, 0x8764213)]
def childPack_37_18 : List GatePacket := [(false, 0x1f00001f, 0x860820862861860, 0x8764215), (false, 0x1f00001f, 0x860820862861860, 0x87642153)]
def childPack_37_20 : List GatePacket := [(false, 0x410411f, 0x860820862861860, 0x865421), (false, 0x410411f, 0x860820862861860, 0x8654213)]
def childPack_37_22 : List GatePacket := [(false, 0x1041041f, 0x860820862861860, 0x765421), (false, 0x1041041f, 0x860820862861860, 0x7654213)]
def childPack_37_24 : List GatePacket := [(false, 0x1041041f, 0x860820822861860, 0x7654218), (false, 0x1041041f, 0x860820822861860, 0x76542183)]
def childPack_37_26 : List GatePacket := [(false, 0x1f7c0000, 0x860820862861860, 0x8763214), (false, 0x1f7c0000, 0x860820862861860, 0x8763215)]
def childPack_37_28 : List GatePacket := [(false, 0x1f7c0000, 0x860820862861860, 0x87632154), (false, 0x47c4104, 0x860820862861860, 0x8653214)]
def childPack_37_30 : List GatePacket := [(false, 0x107d0410, 0x860820822861860, 0x7653218), (false, 0x107d0410, 0x860820822861860, 0x76532184)]
def childPack_37_32 : List GatePacket := [(false, 0x1f410410, 0x860820822861860, 0x76432185), (false, 0x12492492, 0x860820822861860, 0x7543218)]
def childPack_37_34 : List GatePacket := [(false, 0x14514514, 0x860820822861860, 0x6543218), (true, 0x1e79e01e, 0x860820862861860, 0x8765432)]
def childPack_37_36 : List GatePacket := [(true, 0x1e79e01e, 0x860820862861860, 0x87654321), (true, 0x1f7df01f, 0x860820862861860, 0x8765431)]
def childPack_37_38 : List GatePacket := [(true, 0x1f7df01f, 0x860820862861860, 0x87654312), (true, 0x1f7df7c0, 0x860820862861860, 0x8765421)]
def childPack_37_40 : List GatePacket := [(true, 0x1f7df7c0, 0x860820862861860, 0x87654213), (true, 0x1f01f7df, 0x860820862861860, 0x8765321)]
def childPack_37_42 : List GatePacket := [(true, 0x1f01f7df, 0x860820862861860, 0x87653214), (true, 0xf3cf3cf, 0x860820822861860, 0x7654321)]

def restore_37 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_37.2.ws cell target lanes ticket

def childGroups_37 : List (List GatePacket) := [childPack_37_0, childPack_37_2, childPack_37_4, childPack_37_6, childPack_37_8, childPack_37_10, childPack_37_12, childPack_37_14, childPack_37_16, childPack_37_18, childPack_37_20, childPack_37_22, childPack_37_24, childPack_37_26, childPack_37_28, childPack_37_30, childPack_37_32, childPack_37_34, childPack_37_36, childPack_37_38, childPack_37_40, childPack_37_42]

def childReject_37 (ticket : GatePacket) : Bool :=
  let s := restore_37 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_37 : childGroups_37.flatten.map restore_37 = restart_37 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_37_0 : childPack_37_0.all childReject_37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_37_2 : childPack_37_2.all childReject_37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_37_4 : childPack_37_4.all childReject_37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_37_6 : childPack_37_6.all childReject_37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_37_8 : childPack_37_8.all childReject_37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_37_10 : childPack_37_10.all childReject_37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_37_12 : childPack_37_12.all childReject_37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_37_14 : childPack_37_14.all childReject_37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_37_16 : childPack_37_16.all childReject_37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_37_18 : childPack_37_18.all childReject_37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_37_20 : childPack_37_20.all childReject_37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_37_22 : childPack_37_22.all childReject_37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_37_24 : childPack_37_24.all childReject_37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_37_26 : childPack_37_26.all childReject_37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_37_28 : childPack_37_28.all childReject_37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_37_30 : childPack_37_30.all childReject_37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_37_32 : childPack_37_32.all childReject_37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_37_34 : childPack_37_34.all childReject_37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_37_36 : childPack_37_36.all childReject_37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_37_38 : childPack_37_38.all childReject_37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_37_40 : childPack_37_40.all childReject_37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_37_42 : childPack_37_42.all childReject_37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_37 : restart_37.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_37
    (fun c => !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_37 (fun _ => rfl) childGroups_37 child_frontier_37
    ⟨verified_childPack_37_0, verified_childPack_37_2, verified_childPack_37_4, verified_childPack_37_6, verified_childPack_37_8, verified_childPack_37_10, verified_childPack_37_12, verified_childPack_37_14, verified_childPack_37_16, verified_childPack_37_18, verified_childPack_37_20, verified_childPack_37_22, verified_childPack_37_24, verified_childPack_37_26, verified_childPack_37_28, verified_childPack_37_30, verified_childPack_37_32, verified_childPack_37_34, verified_childPack_37_36, verified_childPack_37_38, verified_childPack_37_40, verified_childPack_37_42, True.intro⟩

lemma missedGoal_37 : isGoalW target stalledParent_37.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_37 :
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard
      (8+3) stalledParent_37.1 stalledParent_37.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8
    stalledParent_37 missedGoal_37 children_done_37

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_37 : batchCompute 11 (packetGroup_7.getD 2 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_7.getD 2 (false,0,0,0)) stalledParent_37 rfl rfl parentResult_37

end PEqualNP.Lease125030FastLower.FirstOmitOne
