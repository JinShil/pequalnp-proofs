import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_71_0 : List GatePacket := [(false, 0x83f80003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x8765423), (false, 0x83f80003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x87654231)]
def childPack_71_2 : List GatePacket := [(false, 0x87f840021, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8764325), (false, 0x87f840021, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87643251)]
def childPack_71_4 : List GatePacket := [(false, 0x8bf880022, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x8754321), (false, 0x8bf880022, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8754326)]
def childPack_71_6 : List GatePacket := [(false, 0x8bf880022, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x87543261), (false, 0xc3fc00030, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x7654321)]
def childPack_71_8 : List GatePacket := [(true, 0x7c07c001f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x8765432), (true, 0x7c07c001f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x87654321)]
def childPack_71_10 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x8765431), (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x87654312)]
def childPack_71_12 : List GatePacket := [(true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x8765421), (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x87654213)]
def childPack_71_14 : List GatePacket := [(true, 0xfbef8003e, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8764321), (true, 0xf7df4003d, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8754321)]

def restore_71 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_71.2.ws cell target lanes ticket

def childGroups_71 : List (List GatePacket) := [childPack_71_0, childPack_71_2, childPack_71_4, childPack_71_6, childPack_71_8, childPack_71_10, childPack_71_12, childPack_71_14]

def childReject_71 (ticket : GatePacket) : Bool :=
  let s := restore_71 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_71 : childGroups_71.flatten.map restore_71 = restart_71 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_71_0 : childPack_71_0.all childReject_71 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_71_2 : childPack_71_2.all childReject_71 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_71_4 : childPack_71_4.all childReject_71 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_71_6 : childPack_71_6.all childReject_71 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_71_8 : childPack_71_8.all childReject_71 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_71_10 : childPack_71_10.all childReject_71 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_71_12 : childPack_71_12.all childReject_71 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_71_14 : childPack_71_14.all childReject_71 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_71 : restart_71.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_71
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_71 (fun _ => rfl) childGroups_71 child_frontier_71
    ⟨verified_childPack_71_0, verified_childPack_71_2, verified_childPack_71_4, verified_childPack_71_6, verified_childPack_71_8, verified_childPack_71_10, verified_childPack_71_12, verified_childPack_71_14, True.intro⟩

lemma missedGoal_71 : isGoalW target stalledParent_71.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_71 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_71.1 stalledParent_71.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_71 missedGoal_71 children_done_71

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_71 : batchCompute 11 (packetGroup_14.getD 1 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_14.getD 1 (false,0,0,0)) stalledParent_71 rfl rfl parentResult_71

end PEqualNP.Lease125030FastLower.SecondOmitOne
