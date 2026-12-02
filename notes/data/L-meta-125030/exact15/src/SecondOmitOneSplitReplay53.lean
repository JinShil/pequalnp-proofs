import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_53_0 : List GatePacket := [(false, 0x3ffc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x8765421), (false, 0x7f04003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87653241)]
def childPack_53_2 : List GatePacket := [(false, 0xbf08003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x87643251), (false, 0x43f40003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x8654321)]
def childPack_53_4 : List GatePacket := [(false, 0x83f80003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x765432), (false, 0x83f80003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x7654321)]
def childPack_53_6 : List GatePacket := [(false, 0x4104003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87653142), (false, 0x8208003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8764315)]
def childPack_53_8 : List GatePacket := [(false, 0x8208003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x87643152), (false, 0x20820003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x875431)]
def childPack_53_10 : List GatePacket := [(false, 0x20820003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x8754312), (false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x8654312)]
def childPack_53_12 : List GatePacket := [(false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x7654312), (false, 0x82fc0002, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8764215)]
def childPack_53_14 : List GatePacket := [(false, 0x208fc0008, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x875421), (false, 0xc30c0003, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8763214)]
def childPack_53_16 : List GatePacket := [(false, 0xc30c0003, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8763215), (false, 0xc30c0003, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x87632154)]
def childPack_53_18 : List GatePacket := [(false, 0x249240009, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8753214), (false, 0x451440011, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8653214)]
def childPack_53_20 : List GatePacket := [(false, 0x861840021, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x7653214), (false, 0x28a28000a, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8743215)]
def childPack_53_22 : List GatePacket := [(false, 0x492480012, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8643215), (false, 0x8a2880022, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x7643215)]
def childPack_53_24 : List GatePacket := [(true, 0xfc0fc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x8765432), (true, 0xfc0fc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x87654321)]
def childPack_53_26 : List GatePacket := [(true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x8765431), (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x87654312)]
def childPack_53_28 : List GatePacket := [(true, 0xfbef8003e, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8765321), (true, 0xf7df4003d, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8764321)]

def restore_53 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_53.2.ws cell target lanes ticket

def childGroups_53 : List (List GatePacket) := [childPack_53_0, childPack_53_2, childPack_53_4, childPack_53_6, childPack_53_8, childPack_53_10, childPack_53_12, childPack_53_14, childPack_53_16, childPack_53_18, childPack_53_20, childPack_53_22, childPack_53_24, childPack_53_26, childPack_53_28]

def childReject_53 (ticket : GatePacket) : Bool :=
  let s := restore_53 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_53 : childGroups_53.flatten.map restore_53 = restart_53 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_53_0 : childPack_53_0.all childReject_53 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_53_2 : childPack_53_2.all childReject_53 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_53_4 : childPack_53_4.all childReject_53 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_53_6 : childPack_53_6.all childReject_53 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_53_8 : childPack_53_8.all childReject_53 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_53_10 : childPack_53_10.all childReject_53 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_53_12 : childPack_53_12.all childReject_53 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_53_14 : childPack_53_14.all childReject_53 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_53_16 : childPack_53_16.all childReject_53 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_53_18 : childPack_53_18.all childReject_53 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_53_20 : childPack_53_20.all childReject_53 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_53_22 : childPack_53_22.all childReject_53 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_53_24 : childPack_53_24.all childReject_53 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_53_26 : childPack_53_26.all childReject_53 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_53_28 : childPack_53_28.all childReject_53 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_53 : restart_53.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_53
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_53 (fun _ => rfl) childGroups_53 child_frontier_53
    ⟨verified_childPack_53_0, verified_childPack_53_2, verified_childPack_53_4, verified_childPack_53_6, verified_childPack_53_8, verified_childPack_53_10, verified_childPack_53_12, verified_childPack_53_14, verified_childPack_53_16, verified_childPack_53_18, verified_childPack_53_20, verified_childPack_53_22, verified_childPack_53_24, verified_childPack_53_26, verified_childPack_53_28, True.intro⟩

lemma missedGoal_53 : isGoalW target stalledParent_53.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_53 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_53.1 stalledParent_53.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_53 missedGoal_53 children_done_53

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_53 : batchCompute 11 (packetGroup_10.getD 3 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_10.getD 3 (false,0,0,0)) stalledParent_53 rfl rfl parentResult_53

end PEqualNP.Lease125030FastLower.SecondOmitOne
