import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_134_0 : List GatePacket := [(false, 0x7f04003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9876542), (false, 0x7f04003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765421)]
def childPack_134_2 : List GatePacket := [(false, 0x7f04003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765423), (false, 0x7f04003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x987654231)]
def childPack_134_4 : List GatePacket := [(false, 0x27f240009, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98654321), (false, 0x23f200008, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9865431)]
def childPack_134_6 : List GatePacket := [(false, 0x23f200008, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98654312), (false, 0x8208003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98764213)]
def childPack_134_8 : List GatePacket := [(false, 0x10410003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98754213), (false, 0x20820003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98654213)]
def childPack_134_10 : List GatePacket := [(false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9765421), (false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x97654213)]
def childPack_134_12 : List GatePacket := [(false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654213), (false, 0x82fc0002, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9876321)]
def childPack_134_14 : List GatePacket := [(false, 0x104fc0004, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9875321), (false, 0x208fc0008, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9865321)]
def childPack_134_16 : List GatePacket := [(false, 0x410fc0010, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9765321), (true, 0xf80f8003e, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765432)]
def childPack_134_18 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765431), (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765421)]
def childPack_134_20 : List GatePacket := [(true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x987654213)]

def restore_134 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_134.2.ws cell target lanes ticket

def childGroups_134 : List (List GatePacket) := [childPack_134_0, childPack_134_2, childPack_134_4, childPack_134_6, childPack_134_8, childPack_134_10, childPack_134_12, childPack_134_14, childPack_134_16, childPack_134_18, childPack_134_20]

def childReject_134 (ticket : GatePacket) : Bool :=
  let s := restore_134 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_134 : childGroups_134.flatten.map restore_134 = restart_134 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_134_0 : childPack_134_0.all childReject_134 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_134_2 : childPack_134_2.all childReject_134 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_134_4 : childPack_134_4.all childReject_134 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_134_6 : childPack_134_6.all childReject_134 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_134_8 : childPack_134_8.all childReject_134 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_134_10 : childPack_134_10.all childReject_134 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_134_12 : childPack_134_12.all childReject_134 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_134_14 : childPack_134_14.all childReject_134 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_134_16 : childPack_134_16.all childReject_134 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_134_18 : childPack_134_18.all childReject_134 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_134_20 : childPack_134_20.all childReject_134 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_134 : restart_134.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_134
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_134 (fun _ => rfl) childGroups_134 child_frontier_134
    ⟨verified_childPack_134_0, verified_childPack_134_2, verified_childPack_134_4, verified_childPack_134_6, verified_childPack_134_8, verified_childPack_134_10, verified_childPack_134_12, verified_childPack_134_14, verified_childPack_134_16, verified_childPack_134_18, verified_childPack_134_20, True.intro⟩

lemma missedGoal_134 : isGoalW target stalledParent_134.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_134 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_134.1 stalledParent_134.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_134 missedGoal_134 children_done_134

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_134 : batchCompute 11 (packetGroup_26.getD 4 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_26.getD 4 (false,0,0,0)) stalledParent_134 rfl rfl parentResult_134

end PEqualNP.Lease125030FastLower.SecondOmitOne
