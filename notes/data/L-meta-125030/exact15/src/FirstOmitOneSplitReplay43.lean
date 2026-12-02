import FirstOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_43_0 : List GatePacket := [(false, 0x47c411f, 0x860820862861860, 0x876542), (false, 0x47c411f, 0x860820862861860, 0x8765421)]
def childPack_43_2 : List GatePacket := [(false, 0x47c411f, 0x860820862861860, 0x8765423), (false, 0x47c411f, 0x860820862861860, 0x87654231)]
def childPack_43_4 : List GatePacket := [(false, 0x47c47c4, 0x860820862861860, 0x8765321), (false, 0x47c47c4, 0x860820862861860, 0x87653241)]
def childPack_43_6 : List GatePacket := [(false, 0x1f7c4104, 0x860820862861860, 0x87643251), (false, 0x147d4514, 0x860820822861860, 0x7654328)]
def childPack_43_8 : List GatePacket := [(false, 0x147d4514, 0x860820822861860, 0x76543281), (false, 0x1f7c0000, 0x860820862861860, 0x876431)]
def childPack_43_10 : List GatePacket := [(false, 0x1f7c0000, 0x860820862861860, 0x8764312), (false, 0x1f7c0000, 0x860820862861860, 0x8764315)]
def childPack_43_12 : List GatePacket := [(false, 0x1f7c0000, 0x860820862861860, 0x87643152), (false, 0x107d0410, 0x860820822861860, 0x7654318)]
def childPack_43_14 : List GatePacket := [(false, 0x107d0410, 0x860820822861860, 0x76543182), (false, 0x1f00001f, 0x860820862861860, 0x8764213)]
def childPack_43_16 : List GatePacket := [(false, 0x1f00001f, 0x860820862861860, 0x8764215), (false, 0x1f00001f, 0x860820862861860, 0x87642153)]
def childPack_43_18 : List GatePacket := [(false, 0x1041041f, 0x860820862861860, 0x765421), (false, 0x1041041f, 0x860820862861860, 0x7654213)]
def childPack_43_20 : List GatePacket := [(false, 0x1041041f, 0x860820822861860, 0x7654218), (false, 0x1041041f, 0x860820822861860, 0x76542183)]
def childPack_43_22 : List GatePacket := [(false, 0x1f0007c0, 0x860820862861860, 0x8763214), (false, 0x1f0007c0, 0x860820862861860, 0x8763215)]
def childPack_43_24 : List GatePacket := [(false, 0x1f0007c0, 0x860820862861860, 0x87632154), (false, 0x104107d0, 0x860820862861860, 0x7653214)]
def childPack_43_26 : List GatePacket := [(false, 0x104107d0, 0x860820822861860, 0x76532184), (false, 0x1f041041, 0x860820862861860, 0x874321)]
def childPack_43_28 : List GatePacket := [(false, 0x1f041041, 0x860820862861860, 0x8743215), (false, 0x1f410410, 0x860820822861860, 0x76432185)]
def childPack_43_30 : List GatePacket := [(false, 0x11451451, 0x860820822861860, 0x7543218), (false, 0x12492492, 0x860820822861860, 0x6543218)]
def childPack_43_32 : List GatePacket := [(true, 0x1b01b6db, 0x860820862861860, 0x8765432), (true, 0x1b01b6db, 0x860820862861860, 0x87654321)]
def childPack_43_34 : List GatePacket := [(true, 0x1f01f7df, 0x860820862861860, 0x8765431), (true, 0x1f01f7df, 0x860820862861860, 0x87654312)]
def childPack_43_36 : List GatePacket := [(true, 0x1f7df7c0, 0x860820862861860, 0x8765421), (true, 0x1f7df7c0, 0x860820862861860, 0x87654213)]
def childPack_43_38 : List GatePacket := [(true, 0x1f7df01f, 0x860820862861860, 0x8765321), (true, 0x1f7df01f, 0x860820862861860, 0x87653214)]
def childPack_43_40 : List GatePacket := [(true, 0xf3cf3cf, 0x860820822861860, 0x7654321)]

def restore_43 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_43.2.ws cell target lanes ticket

def childGroups_43 : List (List GatePacket) := [childPack_43_0, childPack_43_2, childPack_43_4, childPack_43_6, childPack_43_8, childPack_43_10, childPack_43_12, childPack_43_14, childPack_43_16, childPack_43_18, childPack_43_20, childPack_43_22, childPack_43_24, childPack_43_26, childPack_43_28, childPack_43_30, childPack_43_32, childPack_43_34, childPack_43_36, childPack_43_38, childPack_43_40]

def childReject_43 (ticket : GatePacket) : Bool :=
  let s := restore_43 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_43 : childGroups_43.flatten.map restore_43 = restart_43 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_43_0 : childPack_43_0.all childReject_43 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_43_2 : childPack_43_2.all childReject_43 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_43_4 : childPack_43_4.all childReject_43 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_43_6 : childPack_43_6.all childReject_43 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_43_8 : childPack_43_8.all childReject_43 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_43_10 : childPack_43_10.all childReject_43 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_43_12 : childPack_43_12.all childReject_43 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_43_14 : childPack_43_14.all childReject_43 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_43_16 : childPack_43_16.all childReject_43 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_43_18 : childPack_43_18.all childReject_43 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_43_20 : childPack_43_20.all childReject_43 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_43_22 : childPack_43_22.all childReject_43 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_43_24 : childPack_43_24.all childReject_43 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_43_26 : childPack_43_26.all childReject_43 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_43_28 : childPack_43_28.all childReject_43 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_43_30 : childPack_43_30.all childReject_43 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_43_32 : childPack_43_32.all childReject_43 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_43_34 : childPack_43_34.all childReject_43 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_43_36 : childPack_43_36.all childReject_43 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_43_38 : childPack_43_38.all childReject_43 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_43_40 : childPack_43_40.all childReject_43 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_43 : restart_43.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_43
    (fun c => !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_43 (fun _ => rfl) childGroups_43 child_frontier_43
    ⟨verified_childPack_43_0, verified_childPack_43_2, verified_childPack_43_4, verified_childPack_43_6, verified_childPack_43_8, verified_childPack_43_10, verified_childPack_43_12, verified_childPack_43_14, verified_childPack_43_16, verified_childPack_43_18, verified_childPack_43_20, verified_childPack_43_22, verified_childPack_43_24, verified_childPack_43_26, verified_childPack_43_28, verified_childPack_43_30, verified_childPack_43_32, verified_childPack_43_34, verified_childPack_43_36, verified_childPack_43_38, verified_childPack_43_40, True.intro⟩

lemma missedGoal_43 : isGoalW target stalledParent_43.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_43 :
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard
      (8+3) stalledParent_43.1 stalledParent_43.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8
    stalledParent_43 missedGoal_43 children_done_43

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_43 : batchCompute 11 (packetGroup_8.getD 3 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_8.getD 3 (false,0,0,0)) stalledParent_43 rfl rfl parentResult_43

end PEqualNP.Lease125030FastLower.FirstOmitOne
