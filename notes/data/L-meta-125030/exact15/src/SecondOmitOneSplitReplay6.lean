import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_6_0 : List GatePacket := [(false, 0x410fc003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x765431), (false, 0x43f40003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x765423)]
def childPack_6_2 : List GatePacket := [(false, 0x43f40003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x7654231), (false, 0x51450003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x754321)]
def childPack_6_4 : List GatePacket := [(false, 0x61860003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x654321), (true, 0xbefbc0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x765432)]
def childPack_6_6 : List GatePacket := [(true, 0xbefbc0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x7654321), (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x765421)]
def childPack_6_8 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x7654213)]

def restore_6 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_6.2.ws cell target lanes ticket

def childGroups_6 : List (List GatePacket) := [childPack_6_0, childPack_6_2, childPack_6_4, childPack_6_6, childPack_6_8]

def childReject_6 (ticket : GatePacket) : Bool :=
  let s := restore_6 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_6 : childGroups_6.flatten.map restore_6 = restart_6 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_6_0 : childPack_6_0.all childReject_6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_6_2 : childPack_6_2.all childReject_6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_6_4 : childPack_6_4.all childReject_6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_6_6 : childPack_6_6.all childReject_6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_6_8 : childPack_6_8.all childReject_6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_6 : restart_6.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_6
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_6 (fun _ => rfl) childGroups_6 child_frontier_6
    ⟨verified_childPack_6_0, verified_childPack_6_2, verified_childPack_6_4, verified_childPack_6_6, verified_childPack_6_8, True.intro⟩

lemma missedGoal_6 : isGoalW target stalledParent_6.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_6 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_6.1 stalledParent_6.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_6 missedGoal_6 children_done_6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_6 : batchCompute 11 (packetGroup_1.getD 1 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_1.getD 1 (false,0,0,0)) stalledParent_6 rfl rfl parentResult_6

end PEqualNP.Lease125030FastLower.SecondOmitOne
