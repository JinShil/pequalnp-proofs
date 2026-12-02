import FirstOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower


def restore_60 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_60.2.ws cell target lanes ticket

def childGroups_60 : List (List GatePacket) := []

def childReject_60 (ticket : GatePacket) : Bool :=
  let s := restore_60 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_60 : childGroups_60.flatten.map restore_60 = restart_60 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_60 : restart_60.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_60
    (fun c => !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_60 (fun _ => rfl) childGroups_60 child_frontier_60
    True.intro

lemma missedGoal_60 : isGoalW target stalledParent_60.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_60 :
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard
      (8+3) stalledParent_60.1 stalledParent_60.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8
    stalledParent_60 missedGoal_60 children_done_60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_60 : batchCompute 11 (packetGroup_12.getD 0 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_12.getD 0 (false,0,0,0)) stalledParent_60 rfl rfl parentResult_60

end PEqualNP.Lease125030FastLower.FirstOmitOne
