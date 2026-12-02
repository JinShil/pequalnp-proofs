import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower


def restore_50 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_50.2.ws cell target lanes ticket

def childGroups_50 : List (List GatePacket) := []

def childReject_50 (ticket : GatePacket) : Bool :=
  let s := restore_50 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_50 : childGroups_50.flatten.map restore_50 = restart_50 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_50 : restart_50.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_50
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_50 (fun _ => rfl) childGroups_50 child_frontier_50
    True.intro

lemma missedGoal_50 : isGoalW target stalledParent_50.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_50 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_50.1 stalledParent_50.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_50 missedGoal_50 children_done_50

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_50 : batchCompute 11 (packetGroup_10.getD 0 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_10.getD 0 (false,0,0,0)) stalledParent_50 rfl rfl parentResult_50

end PEqualNP.Lease125030FastLower.SecondOmitOne
