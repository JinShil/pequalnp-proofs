import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def childPack_76_0 : List GatePacket := [(false, 0x11, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87654231), (false, 0x45144003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x876542)]
def childPack_76_2 : List GatePacket := [(false, 0x45144003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8765421), (false, 0x45144003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8765423)]
def childPack_76_4 : List GatePacket := [(false, 0x45144003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87654231), (false, 0x11000000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87643251)]
def childPack_76_6 : List GatePacket := [(false, 0x47f440011, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8764325), (false, 0x47f440011, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87643251)]
def childPack_76_8 : List GatePacket := [(false, 0x4d34c0013, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8754321), (false, 0x4d34c0013, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x8754326)]
def childPack_76_10 : List GatePacket := [(false, 0x4d34c0013, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x87543261), (false, 0x659640019, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8654321)]
def childPack_76_12 : List GatePacket := [(false, 0xc71c40031, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x7654321), (false, 0x861840021, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x765431)]
def childPack_76_14 : List GatePacket := [(false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x7654213), (false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x764321)]
def childPack_76_16 : List GatePacket := [(false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x7643215), (false, 0x8a2880022, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x7543216)]
def childPack_76_18 : List GatePacket := [(true, 0xbaeb8002e, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8765432), (true, 0xbaeb8002e, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87654321)]
def childPack_76_20 : List GatePacket := [(true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8765421), (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87654213)]
def childPack_76_22 : List GatePacket := [(true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8764321), (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x87643215)]
def childPack_76_24 : List GatePacket := [(true, 0xf7df4003d, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x8754321)]

def restore_76 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_76.2.ws cell target lanes ticket

def childGroups_76 : List (List GatePacket) := [childPack_76_0, childPack_76_2, childPack_76_4, childPack_76_6, childPack_76_8, childPack_76_10, childPack_76_12, childPack_76_14, childPack_76_16, childPack_76_18, childPack_76_20, childPack_76_22, childPack_76_24]

def childReject_76 (ticket : GatePacket) : Bool :=
  let s := restore_76 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_76 : childGroups_76.flatten.map restore_76 = restart_76 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_76_0 : childPack_76_0.all childReject_76 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_76_2 : childPack_76_2.all childReject_76 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_76_4 : childPack_76_4.all childReject_76 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_76_6 : childPack_76_6.all childReject_76 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_76_8 : childPack_76_8.all childReject_76 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_76_10 : childPack_76_10.all childReject_76 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_76_12 : childPack_76_12.all childReject_76 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_76_14 : childPack_76_14.all childReject_76 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_76_16 : childPack_76_16.all childReject_76 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_76_18 : childPack_76_18.all childReject_76 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_76_20 : childPack_76_20.all childReject_76 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_76_22 : childPack_76_22.all childReject_76 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma verified_childPack_76_24 : childPack_76_24.all childReject_76 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_76 : restart_76.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_76
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_76 (fun _ => rfl) childGroups_76 child_frontier_76
    ⟨verified_childPack_76_0, verified_childPack_76_2, verified_childPack_76_4, verified_childPack_76_6, verified_childPack_76_8, verified_childPack_76_10, verified_childPack_76_12, verified_childPack_76_14, verified_childPack_76_16, verified_childPack_76_18, verified_childPack_76_20, verified_childPack_76_22, verified_childPack_76_24, True.intro⟩

lemma missedGoal_76 : isGoalW target stalledParent_76.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_76 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_76.1 stalledParent_76.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_76 missedGoal_76 children_done_76

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_76 : batchCompute 11 (packetGroup_15.getD 1 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_15.getD 1 (false,0,0,0)) stalledParent_76 rfl rfl parentResult_76

end PEqualNP.Lease125030FastLower.SecondOmitOne
