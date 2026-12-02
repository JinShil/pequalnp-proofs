import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_123_0 : List GatePacket := [(false, 0x82fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9876542), (false, 0x82fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765421)]
def childPack_123_2 : List GatePacket := [(false, 0xbf08003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765324), (false, 0xbf08003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x987653241)]
def childPack_123_4 : List GatePacket := [(false, 0xc30c003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98764321), (false, 0x104fc0004, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9875421)]
def childPack_123_6 : List GatePacket := [(false, 0x208fc0008, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9865421), (false, 0x410fc0010, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9765421)]
def childPack_123_8 : List GatePacket := [(false, 0x13f100004, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9875321), (false, 0x13f100004, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98753214)]
def childPack_123_10 : List GatePacket := [(false, 0x23f200008, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98653214), (false, 0x43f400010, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x97653214)]
def childPack_123_12 : List GatePacket := [(false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765321), (false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87653214)]
def childPack_123_14 : List GatePacket := [(true, 0xf7df40000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765432), (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765431)]
def childPack_123_16 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765321), (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x987653214)]

def restore_123 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_123.2.ws cell target lanes ticket

def childGroups_123 : List (List GatePacket) := [childPack_123_0, childPack_123_2, childPack_123_4, childPack_123_6, childPack_123_8, childPack_123_10, childPack_123_12, childPack_123_14, childPack_123_16]

def childReject_123 (ticket : GatePacket) : Bool :=
  let s := restore_123 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_123 : childGroups_123.flatten.map restore_123 = restart_123 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_123_0 : childPack_123_0.all childReject_123 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_123_2 : childPack_123_2.all childReject_123 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_123_4 : childPack_123_4.all childReject_123 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_123_6 : childPack_123_6.all childReject_123 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_123_8 : childPack_123_8.all childReject_123 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_123_10 : childPack_123_10.all childReject_123 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_123_12 : childPack_123_12.all childReject_123 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_123_14 : childPack_123_14.all childReject_123 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_123_16 : childPack_123_16.all childReject_123 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_123 : restart_123.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_123
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_123 (fun _ => rfl) childGroups_123 child_frontier_123
    ⟨verified_childPack_123_0, verified_childPack_123_2, verified_childPack_123_4, verified_childPack_123_6, verified_childPack_123_8, verified_childPack_123_10, verified_childPack_123_12, verified_childPack_123_14, verified_childPack_123_16, True.intro⟩

lemma missedGoal_123 : isGoalW target stalledParent_123.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_123 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_123.1 stalledParent_123.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_123 missedGoal_123 children_done_123

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_123 : batchCompute 11 (packetGroup_24.getD 3 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_24.getD 3 (false,0,0,0)) stalledParent_123 rfl rfl parentResult_123

end PEqualNP.Lease125030FastLower.SecondOmitOne
