import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_139_0 : List GatePacket := [(false, 0x43f40003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9876542), (false, 0x43f40003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765421)]
def childPack_139_2 : List GatePacket := [(false, 0x43f40003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765423), (false, 0x43f40003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x987654231)]
def childPack_139_4 : List GatePacket := [(false, 0x43ffc0010, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9876532), (false, 0x43ffc0010, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765321)]
def childPack_139_6 : List GatePacket := [(false, 0x4bf480012, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98754321), (false, 0x53f500014, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98654321)]
def childPack_139_8 : List GatePacket := [(false, 0xc3fc00030, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654321), (false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765431)]
def childPack_139_10 : List GatePacket := [(false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654312), (false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654213)]
def childPack_139_12 : List GatePacket := [(true, 0xbc0bc002f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765432), (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765431)]
def childPack_139_14 : List GatePacket := [(true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765421), (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x987654213)]

def restore_139 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_139.2.ws cell target lanes ticket

def childGroups_139 : List (List GatePacket) := [childPack_139_0, childPack_139_2, childPack_139_4, childPack_139_6, childPack_139_8, childPack_139_10, childPack_139_12, childPack_139_14]

def childReject_139 (ticket : GatePacket) : Bool :=
  let s := restore_139 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_139 : childGroups_139.flatten.map restore_139 = restart_139 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_139_0 : childPack_139_0.all childReject_139 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_139_2 : childPack_139_2.all childReject_139 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_139_4 : childPack_139_4.all childReject_139 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_139_6 : childPack_139_6.all childReject_139 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_139_8 : childPack_139_8.all childReject_139 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_139_10 : childPack_139_10.all childReject_139 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_139_12 : childPack_139_12.all childReject_139 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_139_14 : childPack_139_14.all childReject_139 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_139 : restart_139.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_139
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_139 (fun _ => rfl) childGroups_139 child_frontier_139
    ⟨verified_childPack_139_0, verified_childPack_139_2, verified_childPack_139_4, verified_childPack_139_6, verified_childPack_139_8, verified_childPack_139_10, verified_childPack_139_12, verified_childPack_139_14, True.intro⟩

lemma missedGoal_139 : isGoalW target stalledParent_139.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_139 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_139.1 stalledParent_139.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_139 missedGoal_139 children_done_139

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_139 : batchCompute 11 (packetGroup_27.getD 4 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_27.getD 4 (false,0,0,0)) stalledParent_139 rfl rfl parentResult_139

end PEqualNP.Lease125030FastLower.SecondOmitOne
