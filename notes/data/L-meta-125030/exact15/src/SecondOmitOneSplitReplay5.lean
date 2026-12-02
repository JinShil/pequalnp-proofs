import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_5_0 : List GatePacket := [(false, 0x208fc003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765421), (false, 0x23f20003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x87653241)]
def childPack_5_2 : List GatePacket := [(false, 0x30c30003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8654321), (false, 0x61860003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x7654321)]
def childPack_5_4 : List GatePacket := [(false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x765431), (false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x7654312)]
def childPack_5_6 : List GatePacket := [(false, 0x410fc0010, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x765421), (false, 0x43f400010, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x7653214)]
def childPack_5_8 : List GatePacket := [(true, 0xdf7dc0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765432), (true, 0xdf7dc0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x87654321)]
def childPack_5_10 : List GatePacket := [(true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765431), (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x87654312)]
def childPack_5_12 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765321), (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x87653214)]

def restore_5 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_5.2.ws cell target lanes ticket

def childGroups_5 : List (List GatePacket) := [childPack_5_0, childPack_5_2, childPack_5_4, childPack_5_6, childPack_5_8, childPack_5_10, childPack_5_12]

def childReject_5 (ticket : GatePacket) : Bool :=
  let s := restore_5 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_5 : childGroups_5.flatten.map restore_5 = restart_5 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_5_0 : childPack_5_0.all childReject_5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_5_2 : childPack_5_2.all childReject_5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_5_4 : childPack_5_4.all childReject_5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_5_6 : childPack_5_6.all childReject_5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_5_8 : childPack_5_8.all childReject_5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_5_10 : childPack_5_10.all childReject_5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_5_12 : childPack_5_12.all childReject_5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_5 : restart_5.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_5
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_5 (fun _ => rfl) childGroups_5 child_frontier_5
    ⟨verified_childPack_5_0, verified_childPack_5_2, verified_childPack_5_4, verified_childPack_5_6, verified_childPack_5_8, verified_childPack_5_10, verified_childPack_5_12, True.intro⟩

lemma missedGoal_5 : isGoalW target stalledParent_5.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_5 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_5.1 stalledParent_5.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_5 missedGoal_5 children_done_5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_5 : batchCompute 11 (packetGroup_1.getD 0 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_1.getD 0 (false,0,0,0)) stalledParent_5 rfl rfl parentResult_5

end PEqualNP.Lease125030FastLower.SecondOmitOne
