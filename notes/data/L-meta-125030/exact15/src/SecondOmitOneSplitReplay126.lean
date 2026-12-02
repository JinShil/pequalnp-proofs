import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_126_0 : List GatePacket := [(false, 0x410fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765431), (false, 0x43f40003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765423)]
def childPack_126_2 : List GatePacket := [(false, 0x43f40003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654231), (false, 0x51450003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8754321)]
def childPack_126_4 : List GatePacket := [(false, 0x61860003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8654321), (false, 0xc30c0003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x7654321)]
def childPack_126_6 : List GatePacket := [(false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x7654213), (true, 0xbefbc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765432)]
def childPack_126_8 : List GatePacket := [(true, 0xbefbc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654321), (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765421)]
def childPack_126_10 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654213)]

def restore_126 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_126.2.ws cell target lanes ticket

def childGroups_126 : List (List GatePacket) := [childPack_126_0, childPack_126_2, childPack_126_4, childPack_126_6, childPack_126_8, childPack_126_10]

def childReject_126 (ticket : GatePacket) : Bool :=
  let s := restore_126 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_126 : childGroups_126.flatten.map restore_126 = restart_126 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_126_0 : childPack_126_0.all childReject_126 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_126_2 : childPack_126_2.all childReject_126 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_126_4 : childPack_126_4.all childReject_126 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_126_6 : childPack_126_6.all childReject_126 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_126_8 : childPack_126_8.all childReject_126 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_126_10 : childPack_126_10.all childReject_126 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_126 : restart_126.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_126
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_126 (fun _ => rfl) childGroups_126 child_frontier_126
    ⟨verified_childPack_126_0, verified_childPack_126_2, verified_childPack_126_4, verified_childPack_126_6, verified_childPack_126_8, verified_childPack_126_10, True.intro⟩

lemma missedGoal_126 : isGoalW target stalledParent_126.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_126 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_126.1 stalledParent_126.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_126 missedGoal_126 children_done_126

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_126 : batchCompute 11 (packetGroup_25.getD 1 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_25.getD 1 (false,0,0,0)) stalledParent_126 rfl rfl parentResult_126

end PEqualNP.Lease125030FastLower.SecondOmitOne
