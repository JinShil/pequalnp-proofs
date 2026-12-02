import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_68_0 : List GatePacket := [(false, 0xbf08003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x98765324), (false, 0xbffc0002, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x9876432)]
def childPack_68_2 : List GatePacket := [(false, 0xbffc0002, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x98764321), (false, 0xff0c0003, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x98754326)]
def childPack_68_4 : List GatePacket := [(false, 0x4bf480012, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x9765432), (false, 0x4bf480012, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x97654321)]
def childPack_68_6 : List GatePacket := [(false, 0x8bf880022, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8765432), (false, 0x8bf880022, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x87654321)]
def childPack_68_8 : List GatePacket := [(false, 0x43f400010, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x9765431), (false, 0x43f400010, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x97654312)]
def childPack_68_10 : List GatePacket := [(false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8765431), (false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x87654312)]
def childPack_68_12 : List GatePacket := [(false, 0xc30c0003, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x98754216), (false, 0x492480012, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x9765421)]
def childPack_68_14 : List GatePacket := [(false, 0x8a2880022, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8765421), (false, 0x20820003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x98653214)]
def childPack_68_16 : List GatePacket := [(false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x9765321), (false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x97653214)]
def childPack_68_18 : List GatePacket := [(false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x87653214), (false, 0x208fc0008, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x9864321)]
def childPack_68_20 : List GatePacket := [(false, 0x249240009, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x98543216), (false, 0x451440011, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x97543216)]
def childPack_68_22 : List GatePacket := [(false, 0x861840021, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x87543216), (true, 0xf40f4003d, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x98765432)]
def childPack_68_24 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x98765431), (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x98765321)]
def childPack_68_26 : List GatePacket := [(true, 0xfbef8003e, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x98754321)]

def restore_68 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_68.2.ws cell target lanes ticket

def childGroups_68 : List (List GatePacket) := [childPack_68_0, childPack_68_2, childPack_68_4, childPack_68_6, childPack_68_8, childPack_68_10, childPack_68_12, childPack_68_14, childPack_68_16, childPack_68_18, childPack_68_20, childPack_68_22, childPack_68_24, childPack_68_26]

def childReject_68 (ticket : GatePacket) : Bool :=
  let s := restore_68 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_68 : childGroups_68.flatten.map restore_68 = restart_68 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_0 : childPack_68_0.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_2 : childPack_68_2.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_4 : childPack_68_4.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_6 : childPack_68_6.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_8 : childPack_68_8.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_10 : childPack_68_10.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_12 : childPack_68_12.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_14 : childPack_68_14.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_16 : childPack_68_16.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_18 : childPack_68_18.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_20 : childPack_68_20.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_22 : childPack_68_22.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_24 : childPack_68_24.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_68_26 : childPack_68_26.all childReject_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_68 : restart_68.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_68
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_68 (fun _ => rfl) childGroups_68 child_frontier_68
    ⟨verified_childPack_68_0, verified_childPack_68_2, verified_childPack_68_4, verified_childPack_68_6, verified_childPack_68_8, verified_childPack_68_10, verified_childPack_68_12, verified_childPack_68_14, verified_childPack_68_16, verified_childPack_68_18, verified_childPack_68_20, verified_childPack_68_22, verified_childPack_68_24, verified_childPack_68_26, True.intro⟩

lemma missedGoal_68 : isGoalW target stalledParent_68.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_68 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_68.1 stalledParent_68.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_68 missedGoal_68 children_done_68

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_68 : batchCompute 11 (packetGroup_13.getD 3 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_13.getD 3 (false,0,0,0)) stalledParent_68 rfl rfl parentResult_68

end PEqualNP.Lease125030FastLower.SecondOmitOne
