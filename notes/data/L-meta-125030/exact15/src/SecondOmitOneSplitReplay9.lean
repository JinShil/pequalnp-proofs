import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_9_0 : List GatePacket := [(false, 0x82fc003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x7654321), (false, 0xbffc0002, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x765423)]
def childPack_9_2 : List GatePacket := [(false, 0xbffc0002, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x7654231), (false, 0xc3fc0003, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x765321)]
def childPack_9_4 : List GatePacket := [(false, 0x492fc0012, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x654321), (false, 0x10410003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x764312)]
def childPack_9_6 : List GatePacket := [(false, 0x20820003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x754312), (false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x654312)]
def childPack_9_8 : List GatePacket := [(false, 0x13f100004, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x76421), (false, 0x13f100004, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x764213)]
def childPack_9_10 : List GatePacket := [(false, 0x43f400010, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x654213), (true, 0xf7d00003d, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x765432)]
def childPack_9_12 : List GatePacket := [(true, 0xf7d00003d, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x7654321), (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x765431)]
def childPack_9_14 : List GatePacket := [(true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x7654312), (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x765421)]
def childPack_9_16 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x7654213)]

def restore_9 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_9.2.ws cell target lanes ticket

def childGroups_9 : List (List GatePacket) := [childPack_9_0, childPack_9_2, childPack_9_4, childPack_9_6, childPack_9_8, childPack_9_10, childPack_9_12, childPack_9_14, childPack_9_16]

def childReject_9 (ticket : GatePacket) : Bool :=
  let s := restore_9 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_9 : childGroups_9.flatten.map restore_9 = restart_9 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_9_0 : childPack_9_0.all childReject_9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_9_2 : childPack_9_2.all childReject_9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_9_4 : childPack_9_4.all childReject_9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_9_6 : childPack_9_6.all childReject_9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_9_8 : childPack_9_8.all childReject_9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_9_10 : childPack_9_10.all childReject_9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_9_12 : childPack_9_12.all childReject_9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_9_14 : childPack_9_14.all childReject_9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_9_16 : childPack_9_16.all childReject_9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_9 : restart_9.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_9
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_9 (fun _ => rfl) childGroups_9 child_frontier_9
    ⟨verified_childPack_9_0, verified_childPack_9_2, verified_childPack_9_4, verified_childPack_9_6, verified_childPack_9_8, verified_childPack_9_10, verified_childPack_9_12, verified_childPack_9_14, verified_childPack_9_16, True.intro⟩

lemma missedGoal_9 : isGoalW target stalledParent_9.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_9 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_9.1 stalledParent_9.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_9 missedGoal_9 children_done_9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_9 : batchCompute 11 (packetGroup_1.getD 4 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_1.getD 4 (false,0,0,0)) stalledParent_9 rfl rfl parentResult_9

end PEqualNP.Lease125030FastLower.SecondOmitOne
