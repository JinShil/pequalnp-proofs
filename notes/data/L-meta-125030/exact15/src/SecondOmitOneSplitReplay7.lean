import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_7_0 : List GatePacket := [(false, 0x410fc003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x876542), (false, 0x410fc003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765421)]
def childPack_7_2 : List GatePacket := [(false, 0x43f40003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765324), (false, 0x43f40003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x87653241)]
def childPack_7_4 : List GatePacket := [(false, 0x51450003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8654321), (false, 0x61860003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x7654321)]
def childPack_7_6 : List GatePacket := [(true, 0xbefbc0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765432), (true, 0xbefbc0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x87654321)]
def childPack_7_8 : List GatePacket := [(true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765431), (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x87654312)]
def childPack_7_10 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765321), (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x87653214)]

def restore_7 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_7.2.ws cell target lanes ticket

def childGroups_7 : List (List GatePacket) := [childPack_7_0, childPack_7_2, childPack_7_4, childPack_7_6, childPack_7_8, childPack_7_10]

def childReject_7 (ticket : GatePacket) : Bool :=
  let s := restore_7 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_7 : childGroups_7.flatten.map restore_7 = restart_7 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_7_0 : childPack_7_0.all childReject_7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_7_2 : childPack_7_2.all childReject_7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_7_4 : childPack_7_4.all childReject_7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_7_6 : childPack_7_6.all childReject_7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_7_8 : childPack_7_8.all childReject_7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_7_10 : childPack_7_10.all childReject_7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_7 : restart_7.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_7
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_7 (fun _ => rfl) childGroups_7 child_frontier_7
    ⟨verified_childPack_7_0, verified_childPack_7_2, verified_childPack_7_4, verified_childPack_7_6, verified_childPack_7_8, verified_childPack_7_10, True.intro⟩

lemma missedGoal_7 : isGoalW target stalledParent_7.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_7 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_7.1 stalledParent_7.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_7 missedGoal_7 children_done_7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_7 : batchCompute 11 (packetGroup_1.getD 2 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_1.getD 2 (false,0,0,0)) stalledParent_7 rfl rfl parentResult_7

end PEqualNP.Lease125030FastLower.SecondOmitOne
