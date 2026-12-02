import SecondOmitOneSplitData
import AllCheckedCertificates
namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower


def restore_51 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_51.2.ws cell target lanes ticket

def childGroups_51 : List (List GatePacket) := []

def childReject_51 (ticket : GatePacket) : Bool :=
  let s := restore_51 ticket
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_51 : childGroups_51.flatten.map restore_51 = restart_51 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_51 : restart_51.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_51
    (fun c => !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_51 (fun _ => rfl) childGroups_51 child_frontier_51
    True.intro

lemma missedGoal_51 : isGoalW target stalledParent_51.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_51 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_51.1 stalledParent_51.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_51 missedGoal_51 children_done_51

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_51 : batchCompute 11 (packetGroup_10.getD 1 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_10.getD 1 (false,0,0,0)) stalledParent_51 rfl rfl parentResult_51

end PEqualNP.Lease125030FastLower.SecondOmitOne
