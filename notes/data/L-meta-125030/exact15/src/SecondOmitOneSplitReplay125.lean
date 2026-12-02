import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_125_0 : List GatePacket := [(false, 0x208fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9876542), (false, 0x208fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765421)]
def childPack_125_2 : List GatePacket := [(false, 0x23f20003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765324), (false, 0x23f20003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x987653241)]
def childPack_125_4 : List GatePacket := [(false, 0x30c30003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98654321), (false, 0x61860003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x97654321)]
def childPack_125_6 : List GatePacket := [(false, 0xa28a0003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654321), (false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9765431)]
def childPack_125_8 : List GatePacket := [(false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x97654312), (false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765431)]
def childPack_125_10 : List GatePacket := [(false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654312), (false, 0x410fc0010, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9765421)]
def childPack_125_12 : List GatePacket := [(false, 0x43f400010, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x97653214), (false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765321)]
def childPack_125_14 : List GatePacket := [(false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87653214), (true, 0xdf7dc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765432)]
def childPack_125_16 : List GatePacket := [(true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765431), (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765321)]
def childPack_125_18 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x987653214)]

def restore_125 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_125.2.ws cell target lanes ticket

def childGroups_125 : List (List GatePacket) := [childPack_125_0, childPack_125_2, childPack_125_4, childPack_125_6, childPack_125_8, childPack_125_10, childPack_125_12, childPack_125_14, childPack_125_16, childPack_125_18]

def childReject_125 (ticket : GatePacket) : Bool :=
  let s := restore_125 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_125 : childGroups_125.flatten.map restore_125 = restart_125 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_125_0 : childPack_125_0.all childReject_125 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_125_2 : childPack_125_2.all childReject_125 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_125_4 : childPack_125_4.all childReject_125 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_125_6 : childPack_125_6.all childReject_125 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_125_8 : childPack_125_8.all childReject_125 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_125_10 : childPack_125_10.all childReject_125 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_125_12 : childPack_125_12.all childReject_125 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_125_14 : childPack_125_14.all childReject_125 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_125_16 : childPack_125_16.all childReject_125 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_125_18 : childPack_125_18.all childReject_125 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_125 : restart_125.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_125
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_125 (fun _ => rfl) childGroups_125 child_frontier_125
    ⟨verified_childPack_125_0, verified_childPack_125_2, verified_childPack_125_4, verified_childPack_125_6, verified_childPack_125_8, verified_childPack_125_10, verified_childPack_125_12, verified_childPack_125_14, verified_childPack_125_16, verified_childPack_125_18, True.intro⟩

lemma missedGoal_125 : isGoalW target stalledParent_125.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_125 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_125.1 stalledParent_125.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_125 missedGoal_125 children_done_125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_125 : batchCompute 11 (packetGroup_25.getD 0 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_25.getD 0 (false,0,0,0)) stalledParent_125 rfl rfl parentResult_125

end PEqualNP.Lease125030FastLower.SecondOmitOne
