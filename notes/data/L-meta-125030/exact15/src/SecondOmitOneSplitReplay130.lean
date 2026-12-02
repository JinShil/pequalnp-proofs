import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_130_0 : List GatePacket := [(false, 0x82fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765432), (false, 0x82fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654321)]
def childPack_130_2 : List GatePacket := [(false, 0xbffc0002, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765423), (false, 0xbffc0002, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654231)]
def childPack_130_4 : List GatePacket := [(false, 0xc3fc0003, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765321), (false, 0x492fc0012, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8654321)]
def childPack_130_6 : List GatePacket := [(false, 0x8a2fc0022, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x7654321), (false, 0x10410003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8764312)]
def childPack_130_8 : List GatePacket := [(false, 0x20820003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8754312), (false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8654312)]
def childPack_130_10 : List GatePacket := [(false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x7654312), (false, 0x13f100004, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x876421)]
def childPack_130_12 : List GatePacket := [(false, 0x13f100004, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8764213), (false, 0x23f200008, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8754213)]
def childPack_130_14 : List GatePacket := [(false, 0x43f400010, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8654213), (false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x7654213)]
def childPack_130_16 : List GatePacket := [(true, 0xf7d00003d, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765432), (true, 0xf7d00003d, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654321)]
def childPack_130_18 : List GatePacket := [(true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765431), (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654312)]
def childPack_130_20 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765421), (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654213)]

def restore_130 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_130.2.ws cell target lanes ticket

def childGroups_130 : List (List GatePacket) := [childPack_130_0, childPack_130_2, childPack_130_4, childPack_130_6, childPack_130_8, childPack_130_10, childPack_130_12, childPack_130_14, childPack_130_16, childPack_130_18, childPack_130_20]

def childReject_130 (ticket : GatePacket) : Bool :=
  let s := restore_130 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_130 : childGroups_130.flatten.map restore_130 = restart_130 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_130_0 : childPack_130_0.all childReject_130 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_130_2 : childPack_130_2.all childReject_130 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_130_4 : childPack_130_4.all childReject_130 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_130_6 : childPack_130_6.all childReject_130 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_130_8 : childPack_130_8.all childReject_130 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_130_10 : childPack_130_10.all childReject_130 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_130_12 : childPack_130_12.all childReject_130 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_130_14 : childPack_130_14.all childReject_130 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_130_16 : childPack_130_16.all childReject_130 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_130_18 : childPack_130_18.all childReject_130 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_130_20 : childPack_130_20.all childReject_130 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_130 : restart_130.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_130
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_130 (fun _ => rfl) childGroups_130 child_frontier_130
    ⟨verified_childPack_130_0, verified_childPack_130_2, verified_childPack_130_4, verified_childPack_130_6, verified_childPack_130_8, verified_childPack_130_10, verified_childPack_130_12, verified_childPack_130_14, verified_childPack_130_16, verified_childPack_130_18, verified_childPack_130_20, True.intro⟩

lemma missedGoal_130 : isGoalW target stalledParent_130.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_130 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_130.1 stalledParent_130.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_130 missedGoal_130 children_done_130

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_130 : batchCompute 11 (packetGroup_26.getD 0 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_26.getD 0 (false,0,0,0)) stalledParent_130 rfl rfl parentResult_130

end PEqualNP.Lease125030FastLower.SecondOmitOne
