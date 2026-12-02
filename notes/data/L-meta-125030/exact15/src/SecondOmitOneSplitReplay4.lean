import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_4_0 : List GatePacket := [(false, 0x104fc003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765421), (false, 0x13f10003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x876532)]
def childPack_4_2 : List GatePacket := [(false, 0x13f10003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765321), (false, 0x13f10003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765324)]
def childPack_4_4 : List GatePacket := [(false, 0x13f10003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x87653241), (false, 0x30c30003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8654321)]
def childPack_4_6 : List GatePacket := [(false, 0x51450003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x7654321), (false, 0x20820003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x865431)]
def childPack_4_8 : List GatePacket := [(false, 0x20820003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8654312), (false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x765431)]
def childPack_4_10 : List GatePacket := [(false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x7654312), (false, 0x410fc0010, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x765421)]
def childPack_4_12 : List GatePacket := [(false, 0x43f400010, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x7653214), (true, 0xefbec0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765432)]
def childPack_4_14 : List GatePacket := [(true, 0xefbec0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x87654321), (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765431)]
def childPack_4_16 : List GatePacket := [(true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x87654312), (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765321)]
def childPack_4_18 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x87653214)]

def restore_4 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_4.2.ws cell target lanes ticket

def childGroups_4 : List (List GatePacket) := [childPack_4_0, childPack_4_2, childPack_4_4, childPack_4_6, childPack_4_8, childPack_4_10, childPack_4_12, childPack_4_14, childPack_4_16, childPack_4_18]

def childReject_4 (ticket : GatePacket) : Bool :=
  let s := restore_4 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_4 : childGroups_4.flatten.map restore_4 = restart_4 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_4_0 : childPack_4_0.all childReject_4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_4_2 : childPack_4_2.all childReject_4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_4_4 : childPack_4_4.all childReject_4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_4_6 : childPack_4_6.all childReject_4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_4_8 : childPack_4_8.all childReject_4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_4_10 : childPack_4_10.all childReject_4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_4_12 : childPack_4_12.all childReject_4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_4_14 : childPack_4_14.all childReject_4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_4_16 : childPack_4_16.all childReject_4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_4_18 : childPack_4_18.all childReject_4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_4 : restart_4.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_4
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_4 (fun _ => rfl) childGroups_4 child_frontier_4
    ⟨verified_childPack_4_0, verified_childPack_4_2, verified_childPack_4_4, verified_childPack_4_6, verified_childPack_4_8, verified_childPack_4_10, verified_childPack_4_12, verified_childPack_4_14, verified_childPack_4_16, verified_childPack_4_18, True.intro⟩

lemma missedGoal_4 : isGoalW target stalledParent_4.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_4 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_4.1 stalledParent_4.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_4 missedGoal_4 children_done_4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_4 : batchCompute 11 (packetGroup_0.getD 4 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_0.getD 4 (false,0,0,0)) stalledParent_4 rfl rfl parentResult_4

end PEqualNP.Lease125030FastLower.SecondOmitOne
