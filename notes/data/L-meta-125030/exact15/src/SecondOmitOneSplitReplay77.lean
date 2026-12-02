import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_77_0 : List GatePacket := [(false, 0x21, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87654231), (false, 0x86184003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8765423)]
def childPack_77_2 : List GatePacket := [(false, 0x86184003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87654231), (false, 0x21000000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87643251)]
def childPack_77_4 : List GatePacket := [(false, 0x87f840021, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8764325), (false, 0x87f840021, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87643251)]
def childPack_77_6 : List GatePacket := [(false, 0x8e38c0023, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8754321), (false, 0x8e38c0023, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x8754326)]
def childPack_77_8 : List GatePacket := [(false, 0x8e38c0023, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x87543261), (false, 0xa69a40029, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8654321)]
def childPack_77_10 : List GatePacket := [(false, 0xc71c40031, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x7654321), (true, 0x79e78001e, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8765432)]
def childPack_77_12 : List GatePacket := [(true, 0x79e78001e, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87654321), (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8765421)]
def childPack_77_14 : List GatePacket := [(true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87654213), (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8764321)]
def childPack_77_16 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87643215), (true, 0xf7df4003d, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x8754321)]

def restore_77 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_77.2.ws cell target lanes ticket

def childGroups_77 : List (List GatePacket) := [childPack_77_0, childPack_77_2, childPack_77_4, childPack_77_6, childPack_77_8, childPack_77_10, childPack_77_12, childPack_77_14, childPack_77_16]

def childReject_77 (ticket : GatePacket) : Bool :=
  let s := restore_77 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_77 : childGroups_77.flatten.map restore_77 = restart_77 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_77_0 : childPack_77_0.all childReject_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_77_2 : childPack_77_2.all childReject_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_77_4 : childPack_77_4.all childReject_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_77_6 : childPack_77_6.all childReject_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_77_8 : childPack_77_8.all childReject_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_77_10 : childPack_77_10.all childReject_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_77_12 : childPack_77_12.all childReject_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_77_14 : childPack_77_14.all childReject_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_77_16 : childPack_77_16.all childReject_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_77 : restart_77.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_77
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_77 (fun _ => rfl) childGroups_77 child_frontier_77
    ⟨verified_childPack_77_0, verified_childPack_77_2, verified_childPack_77_4, verified_childPack_77_6, verified_childPack_77_8, verified_childPack_77_10, verified_childPack_77_12, verified_childPack_77_14, verified_childPack_77_16, True.intro⟩

lemma missedGoal_77 : isGoalW target stalledParent_77.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_77 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_77.1 stalledParent_77.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_77 missedGoal_77 children_done_77

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_77 : batchCompute 11 (packetGroup_15.getD 2 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_15.getD 2 (false,0,0,0)) stalledParent_77 rfl rfl parentResult_77

end PEqualNP.Lease125030FastLower.SecondOmitOne
