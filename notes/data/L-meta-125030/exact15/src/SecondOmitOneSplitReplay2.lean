import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_2_0 : List GatePacket := [(false, 0x3ffc003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765421), (false, 0x13f10003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8754321)]
def childPack_2_2 : List GatePacket := [(false, 0x43f40003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x765432), (false, 0x43f40003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x7654321)]
def childPack_2_4 : List GatePacket := [(false, 0x3ffc0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x876541), (false, 0x3ffc0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765412)]
def childPack_2_6 : List GatePacket := [(false, 0xbf080002, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x876431), (false, 0xbf080002, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8764312)]
def childPack_2_8 : List GatePacket := [(false, 0x13f100004, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8754312), (false, 0x43f400010, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x7654312)]
def childPack_2_10 : List GatePacket := [(false, 0x82fc0002, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x876421), (false, 0x410fc0010, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x765421)]
def childPack_2_12 : List GatePacket := [(true, 0xfc0fc0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765432), (true, 0xfc0fc0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x87654321)]
def childPack_2_14 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765431), (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x87654312)]

def restore_2 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_2.2.ws cell target lanes ticket

def childGroups_2 : List (List GatePacket) := [childPack_2_0, childPack_2_2, childPack_2_4, childPack_2_6, childPack_2_8, childPack_2_10, childPack_2_12, childPack_2_14]

def childReject_2 (ticket : GatePacket) : Bool :=
  let s := restore_2 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_2 : childGroups_2.flatten.map restore_2 = restart_2 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_2_0 : childPack_2_0.all childReject_2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_2_2 : childPack_2_2.all childReject_2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_2_4 : childPack_2_4.all childReject_2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_2_6 : childPack_2_6.all childReject_2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_2_8 : childPack_2_8.all childReject_2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_2_10 : childPack_2_10.all childReject_2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_2_12 : childPack_2_12.all childReject_2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_2_14 : childPack_2_14.all childReject_2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_2 : restart_2.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_2
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_2 (fun _ => rfl) childGroups_2 child_frontier_2
    ⟨verified_childPack_2_0, verified_childPack_2_2, verified_childPack_2_4, verified_childPack_2_6, verified_childPack_2_8, verified_childPack_2_10, verified_childPack_2_12, verified_childPack_2_14, True.intro⟩

lemma missedGoal_2 : isGoalW target stalledParent_2.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_2 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_2.1 stalledParent_2.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_2 missedGoal_2 children_done_2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_2 : batchCompute 11 (packetGroup_0.getD 2 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_0.getD 2 (false,0,0,0)) stalledParent_2 rfl rfl parentResult_2

end PEqualNP.Lease125030FastLower.SecondOmitOne
