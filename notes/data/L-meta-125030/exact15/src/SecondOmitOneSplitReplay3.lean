import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_3_0 : List GatePacket := [(false, 0x3ffc003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x9876532), (false, 0x3ffc003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x98765321)]
def childPack_3_2 : List GatePacket := [(false, 0x13f10003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x9865432), (false, 0x13f10003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x98654321)]
def childPack_3_4 : List GatePacket := [(false, 0x43f40003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765432), (false, 0x43f40003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x87654321)]
def childPack_3_6 : List GatePacket := [(false, 0x10410003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x9865431), (false, 0x10410003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x98654312)]
def childPack_3_8 : List GatePacket := [(false, 0x20820003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x9765431), (false, 0x20820003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x97654312)]
def childPack_3_10 : List GatePacket := [(false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765431), (false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x87654312)]
def childPack_3_12 : List GatePacket := [(false, 0x3ffc0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x9876521), (false, 0x3ffc0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x98765213)]
def childPack_3_14 : List GatePacket := [(false, 0xbf080002, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x9875421), (false, 0xbf080002, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x98754213)]
def childPack_3_16 : List GatePacket := [(false, 0x13f100004, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x9865421), (false, 0x13f100004, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x98654213)]
def childPack_3_18 : List GatePacket := [(false, 0x43f400010, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765421), (false, 0x43f400010, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x87654213)]
def childPack_3_20 : List GatePacket := [(false, 0x82fc0002, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x9875321), (false, 0x410fc0010, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765321)]
def childPack_3_22 : List GatePacket := [(true, 0xfc0fc0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x98765432), (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x98765431)]
def childPack_3_24 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x98765421)]

def restore_3 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_3.2.ws cell target lanes ticket

def childGroups_3 : List (List GatePacket) := [childPack_3_0, childPack_3_2, childPack_3_4, childPack_3_6, childPack_3_8, childPack_3_10, childPack_3_12, childPack_3_14, childPack_3_16, childPack_3_18, childPack_3_20, childPack_3_22, childPack_3_24]

def childReject_3 (ticket : GatePacket) : Bool :=
  let s := restore_3 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_3 : childGroups_3.flatten.map restore_3 = restart_3 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_3_0 : childPack_3_0.all childReject_3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_3_2 : childPack_3_2.all childReject_3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_3_4 : childPack_3_4.all childReject_3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_3_6 : childPack_3_6.all childReject_3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_3_8 : childPack_3_8.all childReject_3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_3_10 : childPack_3_10.all childReject_3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_3_12 : childPack_3_12.all childReject_3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_3_14 : childPack_3_14.all childReject_3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_3_16 : childPack_3_16.all childReject_3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_3_18 : childPack_3_18.all childReject_3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_3_20 : childPack_3_20.all childReject_3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_3_22 : childPack_3_22.all childReject_3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_3_24 : childPack_3_24.all childReject_3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_3 : restart_3.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_3
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_3 (fun _ => rfl) childGroups_3 child_frontier_3
    ⟨verified_childPack_3_0, verified_childPack_3_2, verified_childPack_3_4, verified_childPack_3_6, verified_childPack_3_8, verified_childPack_3_10, verified_childPack_3_12, verified_childPack_3_14, verified_childPack_3_16, verified_childPack_3_18, verified_childPack_3_20, verified_childPack_3_22, verified_childPack_3_24, True.intro⟩

lemma missedGoal_3 : isGoalW target stalledParent_3.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_3 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_3.1 stalledParent_3.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_3 missedGoal_3 children_done_3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_3 : batchCompute 11 (packetGroup_0.getD 3 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_0.getD 3 (false,0,0,0)) stalledParent_3 rfl rfl parentResult_3

end PEqualNP.Lease125030FastLower.SecondOmitOne
