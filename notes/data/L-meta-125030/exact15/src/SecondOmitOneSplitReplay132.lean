import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_132_0 : List GatePacket := [(false, 0x208fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765432), (false, 0x208fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654321)]
def childPack_132_2 : List GatePacket := [(false, 0x23ffc0008, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765423), (false, 0x23ffc0008, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654231)]
def childPack_132_4 : List GatePacket := [(false, 0x30cfc000c, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8754321), (false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x865431)]
def childPack_132_6 : List GatePacket := [(false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8654312), (false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x7654312)]
def childPack_132_8 : List GatePacket := [(false, 0x43f400010, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8654213), (false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x765421)]
def childPack_132_10 : List GatePacket := [(false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x7654213), (true, 0xdf7000037, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765432)]
def childPack_132_12 : List GatePacket := [(true, 0xdf7000037, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654321), (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765431)]
def childPack_132_14 : List GatePacket := [(true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654312), (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765421)]
def childPack_132_16 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654213)]

def restore_132 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_132.2.ws cell target lanes ticket

def childGroups_132 : List (List GatePacket) := [childPack_132_0, childPack_132_2, childPack_132_4, childPack_132_6, childPack_132_8, childPack_132_10, childPack_132_12, childPack_132_14, childPack_132_16]

def childReject_132 (ticket : GatePacket) : Bool :=
  let s := restore_132 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_132 : childGroups_132.flatten.map restore_132 = restart_132 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_132_0 : childPack_132_0.all childReject_132 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_132_2 : childPack_132_2.all childReject_132 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_132_4 : childPack_132_4.all childReject_132 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_132_6 : childPack_132_6.all childReject_132 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_132_8 : childPack_132_8.all childReject_132 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_132_10 : childPack_132_10.all childReject_132 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_132_12 : childPack_132_12.all childReject_132 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_132_14 : childPack_132_14.all childReject_132 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_132_16 : childPack_132_16.all childReject_132 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_132 : restart_132.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_132
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_132 (fun _ => rfl) childGroups_132 child_frontier_132
    ⟨verified_childPack_132_0, verified_childPack_132_2, verified_childPack_132_4, verified_childPack_132_6, verified_childPack_132_8, verified_childPack_132_10, verified_childPack_132_12, verified_childPack_132_14, verified_childPack_132_16, True.intro⟩

lemma missedGoal_132 : isGoalW target stalledParent_132.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_132 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_132.1 stalledParent_132.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_132 missedGoal_132 children_done_132

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_132 : batchCompute 11 (packetGroup_26.getD 2 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_26.getD 2 (false,0,0,0)) stalledParent_132 rfl rfl parentResult_132

end PEqualNP.Lease125030FastLower.SecondOmitOne
