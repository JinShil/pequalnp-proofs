import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_66_0 : List GatePacket := [(false, 0x7f04003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x9876532), (false, 0x7f04003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x98765321)]
def childPack_66_2 : List GatePacket := [(false, 0x7f04003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x98765324), (false, 0xff0c0003, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x9875432)]
def childPack_66_4 : List GatePacket := [(false, 0xff0c0003, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x98754321), (false, 0xff0c0003, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x98754326)]
def childPack_66_6 : List GatePacket := [(false, 0x47f440011, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x9765432), (false, 0x47f440011, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x97654321)]
def childPack_66_8 : List GatePacket := [(false, 0x87f840021, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8765432), (false, 0x87f840021, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87654321)]
def childPack_66_10 : List GatePacket := [(false, 0xbf080002, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x9875431), (false, 0xbf080002, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x98754312)]
def childPack_66_12 : List GatePacket := [(false, 0xbf080002, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x98754316), (false, 0x43f400010, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x9765431)]
def childPack_66_14 : List GatePacket := [(false, 0x43f400010, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x97654312), (false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8765431)]
def childPack_66_16 : List GatePacket := [(false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87654312), (false, 0xc30c0003, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x98754216)]
def childPack_66_18 : List GatePacket := [(false, 0x249240009, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x9865421), (false, 0x8208003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x987532164)]
def childPack_66_20 : List GatePacket := [(false, 0x20820003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x98653214), (false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x9765321)]
def childPack_66_22 : List GatePacket := [(false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x97653214), (false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87653214)]
def childPack_66_24 : List GatePacket := [(false, 0x82fc0002, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x98743216), (false, 0x208fc0008, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x9864321)]
def childPack_66_26 : List GatePacket := [(false, 0x28a28000a, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x98543216), (false, 0x492480012, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x97543216)]
def childPack_66_28 : List GatePacket := [(false, 0x8a2880022, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x87543216), (true, 0xf80f8003e, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x98765432)]
def childPack_66_30 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x98765431), (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x98765321)]
def childPack_66_32 : List GatePacket := [(true, 0xf7df4003d, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x98754321)]

def restore_66 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_66.2.ws cell target lanes ticket

def childGroups_66 : List (List GatePacket) := [childPack_66_0, childPack_66_2, childPack_66_4, childPack_66_6, childPack_66_8, childPack_66_10, childPack_66_12, childPack_66_14, childPack_66_16, childPack_66_18, childPack_66_20, childPack_66_22, childPack_66_24, childPack_66_26, childPack_66_28, childPack_66_30, childPack_66_32]

def childReject_66 (ticket : GatePacket) : Bool :=
  let s := restore_66 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_66 : childGroups_66.flatten.map restore_66 = restart_66 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_66_0 : childPack_66_0.all childReject_66 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_66_2 : childPack_66_2.all childReject_66 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_66_4 : childPack_66_4.all childReject_66 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_66_6 : childPack_66_6.all childReject_66 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_66_8 : childPack_66_8.all childReject_66 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_66_10 : childPack_66_10.all childReject_66 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_66_12 : childPack_66_12.all childReject_66 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_66_14 : childPack_66_14.all childReject_66 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_66_16 : childPack_66_16.all childReject_66 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_66_18 : childPack_66_18.all childReject_66 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_66_20 : childPack_66_20.all childReject_66 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_66_22 : childPack_66_22.all childReject_66 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_66_24 : childPack_66_24.all childReject_66 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_66_26 : childPack_66_26.all childReject_66 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_66_28 : childPack_66_28.all childReject_66 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_66_30 : childPack_66_30.all childReject_66 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_66_32 : childPack_66_32.all childReject_66 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_66 : restart_66.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_66
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_66 (fun _ => rfl) childGroups_66 child_frontier_66
    ⟨verified_childPack_66_0, verified_childPack_66_2, verified_childPack_66_4, verified_childPack_66_6, verified_childPack_66_8, verified_childPack_66_10, verified_childPack_66_12, verified_childPack_66_14, verified_childPack_66_16, verified_childPack_66_18, verified_childPack_66_20, verified_childPack_66_22, verified_childPack_66_24, verified_childPack_66_26, verified_childPack_66_28, verified_childPack_66_30, verified_childPack_66_32, True.intro⟩

lemma missedGoal_66 : isGoalW target stalledParent_66.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_66 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_66.1 stalledParent_66.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_66 missedGoal_66 children_done_66

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_66 : batchCompute 11 (packetGroup_13.getD 1 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_13.getD 1 (false,0,0,0)) stalledParent_66 rfl rfl parentResult_66

end PEqualNP.Lease125030FastLower.SecondOmitOne
