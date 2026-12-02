import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_138_0 : List GatePacket := [(false, 0x23f20003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765423), (false, 0x23f20003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x987654231)]
def childPack_138_2 : List GatePacket := [(false, 0x23ffc0008, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9876532), (false, 0x23ffc0008, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765321)]
def childPack_138_4 : List GatePacket := [(false, 0x27f240009, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98764321), (false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9765421)]
def childPack_138_6 : List GatePacket := [(false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x97654213), (false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654213)]
def childPack_138_8 : List GatePacket := [(false, 0x410fc0010, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9765321), (true, 0xdc0dc0037, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765432)]
def childPack_138_10 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765431), (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765421)]
def childPack_138_12 : List GatePacket := [(true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x987654213)]

def restore_138 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_138.2.ws cell target lanes ticket

def childGroups_138 : List (List GatePacket) := [childPack_138_0, childPack_138_2, childPack_138_4, childPack_138_6, childPack_138_8, childPack_138_10, childPack_138_12]

def childReject_138 (ticket : GatePacket) : Bool :=
  let s := restore_138 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_138 : childGroups_138.flatten.map restore_138 = restart_138 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_138_0 : childPack_138_0.all childReject_138 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_138_2 : childPack_138_2.all childReject_138 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_138_4 : childPack_138_4.all childReject_138 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_138_6 : childPack_138_6.all childReject_138 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_138_8 : childPack_138_8.all childReject_138 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_138_10 : childPack_138_10.all childReject_138 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_138_12 : childPack_138_12.all childReject_138 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_138 : restart_138.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_138
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_138 (fun _ => rfl) childGroups_138 child_frontier_138
    ⟨verified_childPack_138_0, verified_childPack_138_2, verified_childPack_138_4, verified_childPack_138_6, verified_childPack_138_8, verified_childPack_138_10, verified_childPack_138_12, True.intro⟩

lemma missedGoal_138 : isGoalW target stalledParent_138.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_138 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_138.1 stalledParent_138.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_138 missedGoal_138 children_done_138

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_138 : batchCompute 11 (packetGroup_27.getD 3 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_27.getD 3 (false,0,0,0)) stalledParent_138 rfl rfl parentResult_138

end PEqualNP.Lease125030FastLower.SecondOmitOne
