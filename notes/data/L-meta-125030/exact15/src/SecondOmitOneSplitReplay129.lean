import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_129_0 : List GatePacket := [(false, 0x3ffc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765421), (false, 0x3ffc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765423)]
def childPack_129_2 : List GatePacket := [(false, 0x7ffc0001, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765321), (false, 0xbffc0002, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9876432)]
def childPack_129_4 : List GatePacket := [(false, 0xbffc0002, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98764321), (false, 0x13ffc0004, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9875432)]
def childPack_129_6 : List GatePacket := [(false, 0x13ffc0004, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98754321), (false, 0x23ffc0008, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9865432)]
def childPack_129_8 : List GatePacket := [(false, 0x23ffc0008, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98654321), (false, 0x43ffc0010, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9765432)]
def childPack_129_10 : List GatePacket := [(false, 0x43ffc0010, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x97654321), (false, 0x83ffc0020, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654321)]
def childPack_129_12 : List GatePacket := [(false, 0x7f040001, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9876531), (false, 0x7f040001, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765312)]
def childPack_129_14 : List GatePacket := [(false, 0xbf080002, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98764312), (false, 0x13f100004, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9875431)]
def childPack_129_16 : List GatePacket := [(false, 0x13f100004, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98754312), (false, 0x23f200008, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98654312)]
def childPack_129_18 : List GatePacket := [(false, 0x43f400010, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x97654312), (false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654312)]
def childPack_129_20 : List GatePacket := [(false, 0x4104003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9876521), (false, 0x4104003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765213)]
def childPack_129_22 : List GatePacket := [(false, 0x8208003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98764213), (false, 0x10410003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98754213)]
def childPack_129_24 : List GatePacket := [(false, 0x20820003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98654213), (false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9765421)]
def childPack_129_26 : List GatePacket := [(false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x97654213), (false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654213)]
def childPack_129_28 : List GatePacket := [(true, 0xfc000003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765432), (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765431)]
def childPack_129_30 : List GatePacket := [(true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765421)]

def restore_129 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_129.2.ws cell target lanes ticket

def childGroups_129 : List (List GatePacket) := [childPack_129_0, childPack_129_2, childPack_129_4, childPack_129_6, childPack_129_8, childPack_129_10, childPack_129_12, childPack_129_14, childPack_129_16, childPack_129_18, childPack_129_20, childPack_129_22, childPack_129_24, childPack_129_26, childPack_129_28, childPack_129_30]

def childReject_129 (ticket : GatePacket) : Bool :=
  let s := restore_129 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_129 : childGroups_129.flatten.map restore_129 = restart_129 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_129_0 : childPack_129_0.all childReject_129 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_129_2 : childPack_129_2.all childReject_129 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_129_4 : childPack_129_4.all childReject_129 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_129_6 : childPack_129_6.all childReject_129 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_129_8 : childPack_129_8.all childReject_129 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_129_10 : childPack_129_10.all childReject_129 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_129_12 : childPack_129_12.all childReject_129 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_129_14 : childPack_129_14.all childReject_129 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_129_16 : childPack_129_16.all childReject_129 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_129_18 : childPack_129_18.all childReject_129 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_129_20 : childPack_129_20.all childReject_129 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_129_22 : childPack_129_22.all childReject_129 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_129_24 : childPack_129_24.all childReject_129 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_129_26 : childPack_129_26.all childReject_129 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_129_28 : childPack_129_28.all childReject_129 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_129_30 : childPack_129_30.all childReject_129 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_129 : restart_129.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_129
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_129 (fun _ => rfl) childGroups_129 child_frontier_129
    ⟨verified_childPack_129_0, verified_childPack_129_2, verified_childPack_129_4, verified_childPack_129_6, verified_childPack_129_8, verified_childPack_129_10, verified_childPack_129_12, verified_childPack_129_14, verified_childPack_129_16, verified_childPack_129_18, verified_childPack_129_20, verified_childPack_129_22, verified_childPack_129_24, verified_childPack_129_26, verified_childPack_129_28, verified_childPack_129_30, True.intro⟩

lemma missedGoal_129 : isGoalW target stalledParent_129.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_129 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_129.1 stalledParent_129.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_129 missedGoal_129 children_done_129

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_129 : batchCompute 11 (packetGroup_25.getD 4 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_25.getD 4 (false,0,0,0)) stalledParent_129 rfl rfl parentResult_129

end PEqualNP.Lease125030FastLower.SecondOmitOne
