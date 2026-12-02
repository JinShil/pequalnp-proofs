import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_75_0 : List GatePacket := [(false, 0x9, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87654231), (false, 0x24924003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8765423)]
def childPack_75_2 : List GatePacket := [(false, 0x24924003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87654231), (false, 0x9000000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8764325)]
def childPack_75_4 : List GatePacket := [(false, 0x9000000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87643251), (false, 0x27f240009, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87643251)]
def childPack_75_6 : List GatePacket := [(false, 0x2cb2c000b, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8754321), (false, 0x2cb2c000b, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x8754326)]
def childPack_75_8 : List GatePacket := [(false, 0x2cb2c000b, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x87543261), (false, 0x659640019, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8654321)]
def childPack_75_10 : List GatePacket := [(false, 0xa69a40029, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x7654321), (false, 0x451440011, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x865431)]
def childPack_75_12 : List GatePacket := [(false, 0x861840021, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x765431), (false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x865421)]
def childPack_75_14 : List GatePacket := [(false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8654213), (false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x7654213)]
def childPack_75_16 : List GatePacket := [(false, 0x43f400010, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8643215), (false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x764321)]
def childPack_75_18 : List GatePacket := [(false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x7643215), (false, 0x492480012, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x8543216)]
def childPack_75_20 : List GatePacket := [(false, 0x8a2880022, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x7543216), (true, 0xdb6d80036, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8765432)]
def childPack_75_22 : List GatePacket := [(true, 0xdb6d80036, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87654321), (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8765421)]
def childPack_75_24 : List GatePacket := [(true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87654213), (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8764321)]
def childPack_75_26 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87643215), (true, 0xf7df4003d, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x8754321)]

def restore_75 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_75.2.ws cell target lanes ticket

def childGroups_75 : List (List GatePacket) := [childPack_75_0, childPack_75_2, childPack_75_4, childPack_75_6, childPack_75_8, childPack_75_10, childPack_75_12, childPack_75_14, childPack_75_16, childPack_75_18, childPack_75_20, childPack_75_22, childPack_75_24, childPack_75_26]

def childReject_75 (ticket : GatePacket) : Bool :=
  let s := restore_75 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_75 : childGroups_75.flatten.map restore_75 = restart_75 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_75_0 : childPack_75_0.all childReject_75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_75_2 : childPack_75_2.all childReject_75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_75_4 : childPack_75_4.all childReject_75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_75_6 : childPack_75_6.all childReject_75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_75_8 : childPack_75_8.all childReject_75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_75_10 : childPack_75_10.all childReject_75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_75_12 : childPack_75_12.all childReject_75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_75_14 : childPack_75_14.all childReject_75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_75_16 : childPack_75_16.all childReject_75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_75_18 : childPack_75_18.all childReject_75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_75_20 : childPack_75_20.all childReject_75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_75_22 : childPack_75_22.all childReject_75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_75_24 : childPack_75_24.all childReject_75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_75_26 : childPack_75_26.all childReject_75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_75 : restart_75.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_75
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_75 (fun _ => rfl) childGroups_75 child_frontier_75
    ⟨verified_childPack_75_0, verified_childPack_75_2, verified_childPack_75_4, verified_childPack_75_6, verified_childPack_75_8, verified_childPack_75_10, verified_childPack_75_12, verified_childPack_75_14, verified_childPack_75_16, verified_childPack_75_18, verified_childPack_75_20, verified_childPack_75_22, verified_childPack_75_24, verified_childPack_75_26, True.intro⟩

lemma missedGoal_75 : isGoalW target stalledParent_75.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_75 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_75.1 stalledParent_75.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_75 missedGoal_75 children_done_75

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_75 : batchCompute 11 (packetGroup_15.getD 0 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_15.getD 0 (false,0,0,0)) stalledParent_75 rfl rfl parentResult_75

end PEqualNP.Lease125030FastLower.SecondOmitOne
