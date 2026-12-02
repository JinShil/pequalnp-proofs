import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_128_0 : List GatePacket := [(false, 0x83f80003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9876532), (false, 0x83f80003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765321)]
def childPack_128_2 : List GatePacket := [(false, 0x83f80003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765324), (false, 0x83f80003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x987653241)]
def childPack_128_4 : List GatePacket := [(false, 0x92490003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98654321), (false, 0xa28a0003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x97654321)]
def childPack_128_6 : List GatePacket := [(false, 0xc30c0003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654321), (true, 0x7df7c0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765432)]
def childPack_128_8 : List GatePacket := [(true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765431), (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765321)]
def childPack_128_10 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x987653214)]

def restore_128 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_128.2.ws cell target lanes ticket

def childGroups_128 : List (List GatePacket) := [childPack_128_0, childPack_128_2, childPack_128_4, childPack_128_6, childPack_128_8, childPack_128_10]

def childReject_128 (ticket : GatePacket) : Bool :=
  let s := restore_128 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_128 : childGroups_128.flatten.map restore_128 = restart_128 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_128_0 : childPack_128_0.all childReject_128 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_128_2 : childPack_128_2.all childReject_128 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_128_4 : childPack_128_4.all childReject_128 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_128_6 : childPack_128_6.all childReject_128 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_128_8 : childPack_128_8.all childReject_128 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_128_10 : childPack_128_10.all childReject_128 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_128 : restart_128.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_128
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_128 (fun _ => rfl) childGroups_128 child_frontier_128
    ⟨verified_childPack_128_0, verified_childPack_128_2, verified_childPack_128_4, verified_childPack_128_6, verified_childPack_128_8, verified_childPack_128_10, True.intro⟩

lemma missedGoal_128 : isGoalW target stalledParent_128.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_128 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_128.1 stalledParent_128.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_128 missedGoal_128 children_done_128

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_128 : batchCompute 11 (packetGroup_25.getD 3 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_25.getD 3 (false,0,0,0)) stalledParent_128 rfl rfl parentResult_128

end PEqualNP.Lease125030FastLower.SecondOmitOne
