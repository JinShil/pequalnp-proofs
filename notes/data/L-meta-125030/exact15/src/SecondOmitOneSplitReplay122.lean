import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_122_0 : List GatePacket := [(false, 0x7f04003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765324), (false, 0x7f04003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x987653241)]
def childPack_122_2 : List GatePacket := [(false, 0xc30c003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98764321), (false, 0x8208003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9876431)]
def childPack_122_4 : List GatePacket := [(false, 0x8208003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98764312), (false, 0x82fc0002, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9876421)]
def childPack_122_6 : List GatePacket := [(false, 0x104fc0004, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9875421), (false, 0x208fc0008, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9865421)]
def childPack_122_8 : List GatePacket := [(false, 0x410fc0010, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9765421), (false, 0xbf080002, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98763214)]
def childPack_122_10 : List GatePacket := [(false, 0x13f100004, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9875321), (false, 0x13f100004, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98753214)]
def childPack_122_12 : List GatePacket := [(false, 0x23f200008, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98653214), (false, 0x43f400010, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x97653214)]
def childPack_122_14 : List GatePacket := [(false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765321), (false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87653214)]
def childPack_122_16 : List GatePacket := [(true, 0xfbef80000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765432), (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765431)]
def childPack_122_18 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765321), (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x987653214)]

def restore_122 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_122.2.ws cell target lanes ticket

def childGroups_122 : List (List GatePacket) := [childPack_122_0, childPack_122_2, childPack_122_4, childPack_122_6, childPack_122_8, childPack_122_10, childPack_122_12, childPack_122_14, childPack_122_16, childPack_122_18]

def childReject_122 (ticket : GatePacket) : Bool :=
  let s := restore_122 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_122 : childGroups_122.flatten.map restore_122 = restart_122 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_122_0 : childPack_122_0.all childReject_122 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_122_2 : childPack_122_2.all childReject_122 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_122_4 : childPack_122_4.all childReject_122 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_122_6 : childPack_122_6.all childReject_122 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_122_8 : childPack_122_8.all childReject_122 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_122_10 : childPack_122_10.all childReject_122 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_122_12 : childPack_122_12.all childReject_122 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_122_14 : childPack_122_14.all childReject_122 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_122_16 : childPack_122_16.all childReject_122 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_122_18 : childPack_122_18.all childReject_122 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_122 : restart_122.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_122
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_122 (fun _ => rfl) childGroups_122 child_frontier_122
    ⟨verified_childPack_122_0, verified_childPack_122_2, verified_childPack_122_4, verified_childPack_122_6, verified_childPack_122_8, verified_childPack_122_10, verified_childPack_122_12, verified_childPack_122_14, verified_childPack_122_16, verified_childPack_122_18, True.intro⟩

lemma missedGoal_122 : isGoalW target stalledParent_122.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_122 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_122.1 stalledParent_122.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_122 missedGoal_122 children_done_122

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_122 : batchCompute 11 (packetGroup_24.getD 2 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_24.getD 2 (false,0,0,0)) stalledParent_122 rfl rfl parentResult_122

end PEqualNP.Lease125030FastLower.SecondOmitOne
