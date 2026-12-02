import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_127_0 : List GatePacket := [(false, 0x410fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9876542), (false, 0x410fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765421)]
def childPack_127_2 : List GatePacket := [(false, 0x43f40003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765324), (false, 0x43f40003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x987653241)]
def childPack_127_4 : List GatePacket := [(false, 0x51450003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98654321), (false, 0x61860003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x97654321)]
def childPack_127_6 : List GatePacket := [(false, 0xc30c0003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654321), (false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765431)]
def childPack_127_8 : List GatePacket := [(false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654312), (false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765321)]
def childPack_127_10 : List GatePacket := [(false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87653214), (true, 0xbefbc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765432)]
def childPack_127_12 : List GatePacket := [(true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765431), (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765321)]
def childPack_127_14 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x987653214)]

def restore_127 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_127.2.ws cell target lanes ticket

def childGroups_127 : List (List GatePacket) := [childPack_127_0, childPack_127_2, childPack_127_4, childPack_127_6, childPack_127_8, childPack_127_10, childPack_127_12, childPack_127_14]

def childReject_127 (ticket : GatePacket) : Bool :=
  let s := restore_127 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_127 : childGroups_127.flatten.map restore_127 = restart_127 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_127_0 : childPack_127_0.all childReject_127 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_127_2 : childPack_127_2.all childReject_127 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_127_4 : childPack_127_4.all childReject_127 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_127_6 : childPack_127_6.all childReject_127 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_127_8 : childPack_127_8.all childReject_127 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_127_10 : childPack_127_10.all childReject_127 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_127_12 : childPack_127_12.all childReject_127 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_127_14 : childPack_127_14.all childReject_127 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_127 : restart_127.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_127
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_127 (fun _ => rfl) childGroups_127 child_frontier_127
    ⟨verified_childPack_127_0, verified_childPack_127_2, verified_childPack_127_4, verified_childPack_127_6, verified_childPack_127_8, verified_childPack_127_10, verified_childPack_127_12, verified_childPack_127_14, True.intro⟩

lemma missedGoal_127 : isGoalW target stalledParent_127.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_127 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_127.1 stalledParent_127.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_127 missedGoal_127 children_done_127

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_127 : batchCompute 11 (packetGroup_25.getD 2 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_25.getD 2 (false,0,0,0)) stalledParent_127 rfl rfl parentResult_127

end PEqualNP.Lease125030FastLower.SecondOmitOne
