import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_133_0 : List GatePacket := [(false, 0x410fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765432), (false, 0x43ffc0010, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765423)]
def childPack_133_2 : List GatePacket := [(false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x7654312), (false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x7654213)]
def childPack_133_4 : List GatePacket := [(true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765431), (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654312)]
def childPack_133_6 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765421), (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654213)]

def restore_133 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_133.2.ws cell target lanes ticket

def childGroups_133 : List (List GatePacket) := [childPack_133_0, childPack_133_2, childPack_133_4, childPack_133_6]

def childReject_133 (ticket : GatePacket) : Bool :=
  let s := restore_133 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_133 : childGroups_133.flatten.map restore_133 = restart_133 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_133_0 : childPack_133_0.all childReject_133 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_133_2 : childPack_133_2.all childReject_133 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_133_4 : childPack_133_4.all childReject_133 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_133_6 : childPack_133_6.all childReject_133 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_133 : restart_133.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_133
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_133 (fun _ => rfl) childGroups_133 child_frontier_133
    ⟨verified_childPack_133_0, verified_childPack_133_2, verified_childPack_133_4, verified_childPack_133_6, True.intro⟩

lemma missedGoal_133 : isGoalW target stalledParent_133.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_133 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_133.1 stalledParent_133.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_133 missedGoal_133 children_done_133

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_133 : batchCompute 11 (packetGroup_26.getD 3 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_26.getD 3 (false,0,0,0)) stalledParent_133 rfl rfl parentResult_133

end PEqualNP.Lease125030FastLower.SecondOmitOne
