import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_8_0 : List GatePacket := [(false, 0x3ffc003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765421), (false, 0x3ffc003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765423)]
def childPack_8_2 : List GatePacket := [(false, 0x3ffc003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x87654231), (false, 0xbffc0002, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x876432)]
def childPack_8_4 : List GatePacket := [(false, 0xbffc0002, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8764321), (false, 0x43ffc0010, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x765432)]
def childPack_8_6 : List GatePacket := [(false, 0x43ffc0010, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x7654321), (false, 0xbf080002, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8764312)]
def childPack_8_8 : List GatePacket := [(false, 0x13f100004, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x875431), (false, 0x13f100004, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8754312)]
def childPack_8_10 : List GatePacket := [(false, 0x43f400010, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x7654312), (false, 0x10410003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8754213)]
def childPack_8_12 : List GatePacket := [(false, 0x20820003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8654213), (false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x765421)]
def childPack_8_14 : List GatePacket := [(false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x7654213), (true, 0xfc000003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765432)]
def childPack_8_16 : List GatePacket := [(true, 0xfc000003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x87654321), (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765431)]
def childPack_8_18 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x87654312), (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765421)]
def childPack_8_20 : List GatePacket := [(true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x87654213)]

def restore_8 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_8.2.ws cell target lanes ticket

def childGroups_8 : List (List GatePacket) := [childPack_8_0, childPack_8_2, childPack_8_4, childPack_8_6, childPack_8_8, childPack_8_10, childPack_8_12, childPack_8_14, childPack_8_16, childPack_8_18, childPack_8_20]

def childReject_8 (ticket : GatePacket) : Bool :=
  let s := restore_8 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_8 : childGroups_8.flatten.map restore_8 = restart_8 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_8_0 : childPack_8_0.all childReject_8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_8_2 : childPack_8_2.all childReject_8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_8_4 : childPack_8_4.all childReject_8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_8_6 : childPack_8_6.all childReject_8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_8_8 : childPack_8_8.all childReject_8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_8_10 : childPack_8_10.all childReject_8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_8_12 : childPack_8_12.all childReject_8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_8_14 : childPack_8_14.all childReject_8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_8_16 : childPack_8_16.all childReject_8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_8_18 : childPack_8_18.all childReject_8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_8_20 : childPack_8_20.all childReject_8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_8 : restart_8.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_8
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_8 (fun _ => rfl) childGroups_8 child_frontier_8
    ⟨verified_childPack_8_0, verified_childPack_8_2, verified_childPack_8_4, verified_childPack_8_6, verified_childPack_8_8, verified_childPack_8_10, verified_childPack_8_12, verified_childPack_8_14, verified_childPack_8_16, verified_childPack_8_18, verified_childPack_8_20, True.intro⟩

lemma missedGoal_8 : isGoalW target stalledParent_8.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_8 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_8.1 stalledParent_8.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_8 missedGoal_8 children_done_8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_8 : batchCompute 11 (packetGroup_1.getD 3 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_1.getD 3 (false,0,0,0)) stalledParent_8 rfl rfl parentResult_8

end PEqualNP.Lease125030FastLower.SecondOmitOne
