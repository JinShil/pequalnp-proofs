import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_1_0 : List GatePacket := [(false, 0x3ffc003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765421), (false, 0x13f10003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x875432)]
def childPack_1_2 : List GatePacket := [(false, 0x13f10003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8754321), (false, 0x43f40003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x7654321)]
def childPack_1_4 : List GatePacket := [(false, 0x10410003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8754312), (false, 0x20820003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x865431)]
def childPack_1_6 : List GatePacket := [(false, 0x20820003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8654312), (false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x7654312)]
def childPack_1_8 : List GatePacket := [(false, 0x82fc0002, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x876421), (false, 0x410fc0010, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x765421)]
def childPack_1_10 : List GatePacket := [(true, 0xfc0fc0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765432), (true, 0xfc0fc0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x87654321)]
def childPack_1_12 : List GatePacket := [(true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765431), (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x87654312)]

def restore_1 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_1.2.ws cell target lanes ticket

def childGroups_1 : List (List GatePacket) := [childPack_1_0, childPack_1_2, childPack_1_4, childPack_1_6, childPack_1_8, childPack_1_10, childPack_1_12]

def childReject_1 (ticket : GatePacket) : Bool :=
  let s := restore_1 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_1 : childGroups_1.flatten.map restore_1 = restart_1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_1_0 : childPack_1_0.all childReject_1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_1_2 : childPack_1_2.all childReject_1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_1_4 : childPack_1_4.all childReject_1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_1_6 : childPack_1_6.all childReject_1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_1_8 : childPack_1_8.all childReject_1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_1_10 : childPack_1_10.all childReject_1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_1_12 : childPack_1_12.all childReject_1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_1 : restart_1.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_1
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_1 (fun _ => rfl) childGroups_1 child_frontier_1
    ⟨verified_childPack_1_0, verified_childPack_1_2, verified_childPack_1_4, verified_childPack_1_6, verified_childPack_1_8, verified_childPack_1_10, verified_childPack_1_12, True.intro⟩

lemma missedGoal_1 : isGoalW target stalledParent_1.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_1 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_1.1 stalledParent_1.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_1 missedGoal_1 children_done_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_1 : batchCompute 11 (packetGroup_0.getD 1 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_0.getD 1 (false,0,0,0)) stalledParent_1 rfl rfl parentResult_1

end PEqualNP.Lease125030FastLower.SecondOmitOne
