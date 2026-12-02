import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_124_0 : List GatePacket := [(false, 0x104fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9876542), (false, 0x104fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765421)]
def childPack_124_2 : List GatePacket := [(false, 0x13f10003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9876532), (false, 0x13f10003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765321)]
def childPack_124_4 : List GatePacket := [(false, 0x13f10003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765324), (false, 0x13f10003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x987653241)]
def childPack_124_6 : List GatePacket := [(false, 0x30c30003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98654321), (false, 0x51450003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x97654321)]
def childPack_124_8 : List GatePacket := [(false, 0x92490003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654321), (false, 0x20820003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9865431)]
def childPack_124_10 : List GatePacket := [(false, 0x20820003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98654312), (false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9765431)]
def childPack_124_12 : List GatePacket := [(false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x97654312), (false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765431)]
def childPack_124_14 : List GatePacket := [(false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654312), (false, 0x208fc0008, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9865421)]
def childPack_124_16 : List GatePacket := [(false, 0x410fc0010, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9765421), (false, 0x23f200008, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98653214)]
def childPack_124_18 : List GatePacket := [(false, 0x43f400010, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x97653214), (false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765321)]
def childPack_124_20 : List GatePacket := [(false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87653214), (true, 0xefbec0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765432)]
def childPack_124_22 : List GatePacket := [(true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765431), (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765321)]
def childPack_124_24 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x987653214)]

def restore_124 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_124.2.ws cell target lanes ticket

def childGroups_124 : List (List GatePacket) := [childPack_124_0, childPack_124_2, childPack_124_4, childPack_124_6, childPack_124_8, childPack_124_10, childPack_124_12, childPack_124_14, childPack_124_16, childPack_124_18, childPack_124_20, childPack_124_22, childPack_124_24]

def childReject_124 (ticket : GatePacket) : Bool :=
  let s := restore_124 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_124 : childGroups_124.flatten.map restore_124 = restart_124 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_124_0 : childPack_124_0.all childReject_124 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_124_2 : childPack_124_2.all childReject_124 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_124_4 : childPack_124_4.all childReject_124 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_124_6 : childPack_124_6.all childReject_124 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_124_8 : childPack_124_8.all childReject_124 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_124_10 : childPack_124_10.all childReject_124 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_124_12 : childPack_124_12.all childReject_124 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_124_14 : childPack_124_14.all childReject_124 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_124_16 : childPack_124_16.all childReject_124 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_124_18 : childPack_124_18.all childReject_124 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_124_20 : childPack_124_20.all childReject_124 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_124_22 : childPack_124_22.all childReject_124 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_124_24 : childPack_124_24.all childReject_124 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_124 : restart_124.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_124
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_124 (fun _ => rfl) childGroups_124 child_frontier_124
    ⟨verified_childPack_124_0, verified_childPack_124_2, verified_childPack_124_4, verified_childPack_124_6, verified_childPack_124_8, verified_childPack_124_10, verified_childPack_124_12, verified_childPack_124_14, verified_childPack_124_16, verified_childPack_124_18, verified_childPack_124_20, verified_childPack_124_22, verified_childPack_124_24, True.intro⟩

lemma missedGoal_124 : isGoalW target stalledParent_124.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_124 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_124.1 stalledParent_124.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_124 missedGoal_124 children_done_124

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_124 : batchCompute 11 (packetGroup_24.getD 4 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_24.getD 4 (false,0,0,0)) stalledParent_124 rfl rfl parentResult_124

end PEqualNP.Lease125030FastLower.SecondOmitOne
