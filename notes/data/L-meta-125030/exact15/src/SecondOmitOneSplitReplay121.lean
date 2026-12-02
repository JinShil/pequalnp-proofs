import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_121_0 : List GatePacket := [(false, 0x7f04003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765423), (false, 0x7f04003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654231)]
def childPack_121_2 : List GatePacket := [(false, 0xc30c003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765321), (false, 0x104fc0004, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x876431)]
def childPack_121_4 : List GatePacket := [(false, 0x208fc0008, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x875431), (false, 0x410fc0010, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x865431)]
def childPack_121_6 : List GatePacket := [(false, 0xbf080002, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765213), (false, 0x13f100004, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x876421)]
def childPack_121_8 : List GatePacket := [(false, 0x13f100004, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8764213), (false, 0x23f200008, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8754213)]
def childPack_121_10 : List GatePacket := [(false, 0x43f400010, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8654213), (false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x765421)]
def childPack_121_12 : List GatePacket := [(false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x7654213), (true, 0xfbef80000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765432)]
def childPack_121_14 : List GatePacket := [(true, 0xfbef80000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654321), (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765421)]
def childPack_121_16 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654213)]

def restore_121 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_121.2.ws cell target lanes ticket

def childGroups_121 : List (List GatePacket) := [childPack_121_0, childPack_121_2, childPack_121_4, childPack_121_6, childPack_121_8, childPack_121_10, childPack_121_12, childPack_121_14, childPack_121_16]

def childReject_121 (ticket : GatePacket) : Bool :=
  let s := restore_121 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_121 : childGroups_121.flatten.map restore_121 = restart_121 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_121_0 : childPack_121_0.all childReject_121 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_121_2 : childPack_121_2.all childReject_121 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_121_4 : childPack_121_4.all childReject_121 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_121_6 : childPack_121_6.all childReject_121 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_121_8 : childPack_121_8.all childReject_121 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_121_10 : childPack_121_10.all childReject_121 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_121_12 : childPack_121_12.all childReject_121 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_121_14 : childPack_121_14.all childReject_121 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_121_16 : childPack_121_16.all childReject_121 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_121 : restart_121.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_121
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_121 (fun _ => rfl) childGroups_121 child_frontier_121
    ⟨verified_childPack_121_0, verified_childPack_121_2, verified_childPack_121_4, verified_childPack_121_6, verified_childPack_121_8, verified_childPack_121_10, verified_childPack_121_12, verified_childPack_121_14, verified_childPack_121_16, True.intro⟩

lemma missedGoal_121 : isGoalW target stalledParent_121.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_121 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_121.1 stalledParent_121.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_121 missedGoal_121 children_done_121

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_121 : batchCompute 11 (packetGroup_24.getD 1 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_24.getD 1 (false,0,0,0)) stalledParent_121 rfl rfl parentResult_121

end PEqualNP.Lease125030FastLower.SecondOmitOne
