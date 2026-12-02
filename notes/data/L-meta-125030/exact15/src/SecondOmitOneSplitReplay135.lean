import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_135_0 : List GatePacket := [(false, 0xbf08003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765423), (false, 0xbf08003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x987654231)]
def childPack_135_2 : List GatePacket := [(false, 0xbffc0002, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9876532), (false, 0xbffc0002, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765321)]
def childPack_135_4 : List GatePacket := [(false, 0x1bf180006, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98754321), (false, 0x4bf480012, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x97654321)]
def childPack_135_6 : List GatePacket := [(false, 0x8bf880022, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654321), (false, 0x13f100004, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9875431)]
def childPack_135_8 : List GatePacket := [(false, 0x13f100004, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98754312), (false, 0x43f400010, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9765431)]
def childPack_135_10 : List GatePacket := [(false, 0x43f400010, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x97654312), (false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765431)]
def childPack_135_12 : List GatePacket := [(false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654312), (false, 0x10410003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98754213)]
def childPack_135_14 : List GatePacket := [(false, 0x20820003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98654213), (false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9765421)]
def childPack_135_16 : List GatePacket := [(false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x97654213), (false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654213)]
def childPack_135_18 : List GatePacket := [(false, 0x104fc0004, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9875321), (false, 0x208fc0008, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9865321)]
def childPack_135_20 : List GatePacket := [(false, 0x410fc0010, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9765321), (true, 0xf40f4003d, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765432)]
def childPack_135_22 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765431), (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765421)]
def childPack_135_24 : List GatePacket := [(true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x987654213)]

def restore_135 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_135.2.ws cell target lanes ticket

def childGroups_135 : List (List GatePacket) := [childPack_135_0, childPack_135_2, childPack_135_4, childPack_135_6, childPack_135_8, childPack_135_10, childPack_135_12, childPack_135_14, childPack_135_16, childPack_135_18, childPack_135_20, childPack_135_22, childPack_135_24]

def childReject_135 (ticket : GatePacket) : Bool :=
  let s := restore_135 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_135 : childGroups_135.flatten.map restore_135 = restart_135 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_135_0 : childPack_135_0.all childReject_135 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_135_2 : childPack_135_2.all childReject_135 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_135_4 : childPack_135_4.all childReject_135 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_135_6 : childPack_135_6.all childReject_135 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_135_8 : childPack_135_8.all childReject_135 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_135_10 : childPack_135_10.all childReject_135 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_135_12 : childPack_135_12.all childReject_135 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_135_14 : childPack_135_14.all childReject_135 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_135_16 : childPack_135_16.all childReject_135 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_135_18 : childPack_135_18.all childReject_135 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_135_20 : childPack_135_20.all childReject_135 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_135_22 : childPack_135_22.all childReject_135 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_135_24 : childPack_135_24.all childReject_135 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_135 : restart_135.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_135
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_135 (fun _ => rfl) childGroups_135 child_frontier_135
    ⟨verified_childPack_135_0, verified_childPack_135_2, verified_childPack_135_4, verified_childPack_135_6, verified_childPack_135_8, verified_childPack_135_10, verified_childPack_135_12, verified_childPack_135_14, verified_childPack_135_16, verified_childPack_135_18, verified_childPack_135_20, verified_childPack_135_22, verified_childPack_135_24, True.intro⟩

lemma missedGoal_135 : isGoalW target stalledParent_135.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_135 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_135.1 stalledParent_135.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_135 missedGoal_135 children_done_135

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_135 : batchCompute 11 (packetGroup_27.getD 0 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_27.getD 0 (false,0,0,0)) stalledParent_135 rfl rfl parentResult_135

end PEqualNP.Lease125030FastLower.SecondOmitOne
