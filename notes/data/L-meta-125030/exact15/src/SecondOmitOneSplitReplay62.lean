import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_62_0 : List GatePacket := [(false, 0x83f80003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x876532), (false, 0x83f80003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x8765321)]
def childPack_62_2 : List GatePacket := [(false, 0x83f80003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x8765324), (false, 0x83f80003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x87653241)]
def childPack_62_4 : List GatePacket := [(false, 0x86184003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8764325), (false, 0x86184003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87643251)]
def childPack_62_6 : List GatePacket := [(false, 0x8a288003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8754326), (false, 0x8a288003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x87543261)]
def childPack_62_8 : List GatePacket := [(false, 0xa28a0003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x8654321), (false, 0xc30c0003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x7654321)]
def childPack_62_10 : List GatePacket := [(true, 0x7df7c0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x8765432), (true, 0x7df7c0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x87654321)]
def childPack_62_12 : List GatePacket := [(true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x8765431), (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x87654312)]
def childPack_62_14 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x8765321), (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x87653214)]
def childPack_62_16 : List GatePacket := [(true, 0xfbef8003e, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8764321), (true, 0xf7df4003d, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8754321)]

def restore_62 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_62.2.ws cell target lanes ticket

def childGroups_62 : List (List GatePacket) := [childPack_62_0, childPack_62_2, childPack_62_4, childPack_62_6, childPack_62_8, childPack_62_10, childPack_62_12, childPack_62_14, childPack_62_16]

def childReject_62 (ticket : GatePacket) : Bool :=
  let s := restore_62 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_62 : childGroups_62.flatten.map restore_62 = restart_62 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_62_0 : childPack_62_0.all childReject_62 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_62_2 : childPack_62_2.all childReject_62 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_62_4 : childPack_62_4.all childReject_62 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_62_6 : childPack_62_6.all childReject_62 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_62_8 : childPack_62_8.all childReject_62 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_62_10 : childPack_62_10.all childReject_62 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_62_12 : childPack_62_12.all childReject_62 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_62_14 : childPack_62_14.all childReject_62 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_62_16 : childPack_62_16.all childReject_62 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_62 : restart_62.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_62
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_62 (fun _ => rfl) childGroups_62 child_frontier_62
    ⟨verified_childPack_62_0, verified_childPack_62_2, verified_childPack_62_4, verified_childPack_62_6, verified_childPack_62_8, verified_childPack_62_10, verified_childPack_62_12, verified_childPack_62_14, verified_childPack_62_16, True.intro⟩

lemma missedGoal_62 : isGoalW target stalledParent_62.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_62 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_62.1 stalledParent_62.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_62 missedGoal_62 children_done_62

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_62 : batchCompute 11 (packetGroup_12.getD 2 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_12.getD 2 (false,0,0,0)) stalledParent_62 rfl rfl parentResult_62

end PEqualNP.Lease125030FastLower.SecondOmitOne
