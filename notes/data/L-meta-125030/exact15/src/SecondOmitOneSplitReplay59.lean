import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_59_0 : List GatePacket := [(false, 0x208fc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x876542), (false, 0x208fc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x8765421)]
def childPack_59_2 : List GatePacket := [(false, 0x23f20003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x87653241), (false, 0x24924003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8764325)]
def childPack_59_4 : List GatePacket := [(false, 0x24924003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87643251), (false, 0x28a28003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8754326)]
def childPack_59_6 : List GatePacket := [(false, 0x28a28003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x87543261), (false, 0x61860003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x8654321)]
def childPack_59_8 : List GatePacket := [(false, 0xa28a0003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x7654321), (false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x865431)]
def childPack_59_10 : List GatePacket := [(false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x8654312), (false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x765431)]
def childPack_59_12 : List GatePacket := [(false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x7654312), (false, 0x43f400010, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x8653214)]
def childPack_59_14 : List GatePacket := [(false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x765321), (false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x7653214)]
def childPack_59_16 : List GatePacket := [(false, 0x451440011, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8643215), (false, 0x861840021, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x7643215)]
def childPack_59_18 : List GatePacket := [(false, 0x492480012, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8543216), (false, 0x8a2880022, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x7543216)]
def childPack_59_20 : List GatePacket := [(true, 0xdf7dc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x8765432), (true, 0xdf7dc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x87654321)]
def childPack_59_22 : List GatePacket := [(true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x8765431), (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x87654312)]
def childPack_59_24 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x8765321), (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x87653214)]
def childPack_59_26 : List GatePacket := [(true, 0xfbef8003e, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8764321), (true, 0xf7df4003d, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8754321)]

def restore_59 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_59.2.ws cell target lanes ticket

def childGroups_59 : List (List GatePacket) := [childPack_59_0, childPack_59_2, childPack_59_4, childPack_59_6, childPack_59_8, childPack_59_10, childPack_59_12, childPack_59_14, childPack_59_16, childPack_59_18, childPack_59_20, childPack_59_22, childPack_59_24, childPack_59_26]

def childReject_59 (ticket : GatePacket) : Bool :=
  let s := restore_59 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_59 : childGroups_59.flatten.map restore_59 = restart_59 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_59_0 : childPack_59_0.all childReject_59 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_59_2 : childPack_59_2.all childReject_59 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_59_4 : childPack_59_4.all childReject_59 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_59_6 : childPack_59_6.all childReject_59 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_59_8 : childPack_59_8.all childReject_59 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_59_10 : childPack_59_10.all childReject_59 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_59_12 : childPack_59_12.all childReject_59 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_59_14 : childPack_59_14.all childReject_59 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_59_16 : childPack_59_16.all childReject_59 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_59_18 : childPack_59_18.all childReject_59 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_59_20 : childPack_59_20.all childReject_59 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_59_22 : childPack_59_22.all childReject_59 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_59_24 : childPack_59_24.all childReject_59 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_59_26 : childPack_59_26.all childReject_59 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_59 : restart_59.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_59
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_59 (fun _ => rfl) childGroups_59 child_frontier_59
    ⟨verified_childPack_59_0, verified_childPack_59_2, verified_childPack_59_4, verified_childPack_59_6, verified_childPack_59_8, verified_childPack_59_10, verified_childPack_59_12, verified_childPack_59_14, verified_childPack_59_16, verified_childPack_59_18, verified_childPack_59_20, verified_childPack_59_22, verified_childPack_59_24, verified_childPack_59_26, True.intro⟩

lemma missedGoal_59 : isGoalW target stalledParent_59.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_59 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_59.1 stalledParent_59.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_59 missedGoal_59 children_done_59

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_59 : batchCompute 11 (packetGroup_11.getD 4 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_11.getD 4 (false,0,0,0)) stalledParent_59 rfl rfl parentResult_59

end PEqualNP.Lease125030FastLower.SecondOmitOne
