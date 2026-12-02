import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_136_0 : List GatePacket := [(false, 0x13f10003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765432), (false, 0x13f10003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654321)]
def childPack_136_2 : List GatePacket := [(false, 0x13ffc0004, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765421), (false, 0x1bf180006, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8764321)]
def childPack_136_4 : List GatePacket := [(false, 0x53f500014, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8654321), (false, 0x93f900024, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x7654321)]
def childPack_136_6 : List GatePacket := [(false, 0x20820003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8754312), (false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8654312)]
def childPack_136_8 : List GatePacket := [(false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x7654312), (false, 0x410fc0010, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x865421)]
def childPack_136_10 : List GatePacket := [(true, 0xec0ec003b, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765432), (true, 0xec0ec003b, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654321)]
def childPack_136_12 : List GatePacket := [(true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765431), (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654312)]

def restore_136 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_136.2.ws cell target lanes ticket

def childGroups_136 : List (List GatePacket) := [childPack_136_0, childPack_136_2, childPack_136_4, childPack_136_6, childPack_136_8, childPack_136_10, childPack_136_12]

def childReject_136 (ticket : GatePacket) : Bool :=
  let s := restore_136 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_136 : childGroups_136.flatten.map restore_136 = restart_136 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_136_0 : childPack_136_0.all childReject_136 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_136_2 : childPack_136_2.all childReject_136 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_136_4 : childPack_136_4.all childReject_136 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_136_6 : childPack_136_6.all childReject_136 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_136_8 : childPack_136_8.all childReject_136 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_136_10 : childPack_136_10.all childReject_136 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_136_12 : childPack_136_12.all childReject_136 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_136 : restart_136.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_136
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_136 (fun _ => rfl) childGroups_136 child_frontier_136
    ⟨verified_childPack_136_0, verified_childPack_136_2, verified_childPack_136_4, verified_childPack_136_6, verified_childPack_136_8, verified_childPack_136_10, verified_childPack_136_12, True.intro⟩

lemma missedGoal_136 : isGoalW target stalledParent_136.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_136 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_136.1 stalledParent_136.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_136 missedGoal_136 children_done_136

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_136 : batchCompute 11 (packetGroup_27.getD 1 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_27.getD 1 (false,0,0,0)) stalledParent_136 rfl rfl parentResult_136

end PEqualNP.Lease125030FastLower.SecondOmitOne
