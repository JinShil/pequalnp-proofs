import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_131_0 : List GatePacket := [(false, 0x104fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765432), (false, 0x13ffc0004, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765423)]
def childPack_131_2 : List GatePacket := [(false, 0x20820003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8754312), (false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x865431)]
def childPack_131_4 : List GatePacket := [(false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8654312), (false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x7654312)]
def childPack_131_6 : List GatePacket := [(false, 0x23f200008, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8754213), (false, 0x43f400010, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8654213)]
def childPack_131_8 : List GatePacket := [(false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x7654213), (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765431)]
def childPack_131_10 : List GatePacket := [(true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654312), (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765421)]
def childPack_131_12 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654213)]

def restore_131 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_131.2.ws cell target lanes ticket

def childGroups_131 : List (List GatePacket) := [childPack_131_0, childPack_131_2, childPack_131_4, childPack_131_6, childPack_131_8, childPack_131_10, childPack_131_12]

def childReject_131 (ticket : GatePacket) : Bool :=
  let s := restore_131 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_131 : childGroups_131.flatten.map restore_131 = restart_131 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_131_0 : childPack_131_0.all childReject_131 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_131_2 : childPack_131_2.all childReject_131 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_131_4 : childPack_131_4.all childReject_131 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_131_6 : childPack_131_6.all childReject_131 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_131_8 : childPack_131_8.all childReject_131 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_131_10 : childPack_131_10.all childReject_131 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_131_12 : childPack_131_12.all childReject_131 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_131 : restart_131.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_131
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_131 (fun _ => rfl) childGroups_131 child_frontier_131
    ⟨verified_childPack_131_0, verified_childPack_131_2, verified_childPack_131_4, verified_childPack_131_6, verified_childPack_131_8, verified_childPack_131_10, verified_childPack_131_12, True.intro⟩

lemma missedGoal_131 : isGoalW target stalledParent_131.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_131 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_131.1 stalledParent_131.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_131 missedGoal_131 children_done_131

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_131 : batchCompute 11 (packetGroup_26.getD 1 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_26.getD 1 (false,0,0,0)) stalledParent_131 rfl rfl parentResult_131

end PEqualNP.Lease125030FastLower.SecondOmitOne
