import AllCheckedCertificates
import FirstOmitOneSplitReplay2Leaf0
import FirstOmitOneSplitReplay2Leaf2
import FirstOmitOneSplitReplay2Leaf4
import FirstOmitOneSplitReplay2Leaf6
import FirstOmitOneSplitReplay2Leaf8
import FirstOmitOneSplitReplay2Leaf10
import FirstOmitOneSplitReplay2Leaf12
import FirstOmitOneSplitReplay2Leaf14
import FirstOmitOneSplitReplay2Leaf16
import FirstOmitOneSplitReplay2Leaf18
import FirstOmitOneSplitReplay2Leaf20
import FirstOmitOneSplitReplay2Leaf22
import FirstOmitOneSplitReplay2Leaf24
import FirstOmitOneSplitReplay2Leaf26
import FirstOmitOneSplitReplay2Leaf28
import FirstOmitOneSplitReplay2Leaf30
import FirstOmitOneSplitReplay2Leaf32
import FirstOmitOneSplitReplay2Leaf34
import FirstOmitOneSplitReplay2Leaf36
import FirstOmitOneSplitReplay2Leaf38
import FirstOmitOneSplitReplay2Leaf40
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_2 : restart_2.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_2 (fun c => !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2)
    childReject_2 (fun _ => rfl) childGroups_2 child_frontier_2
    ⟨verified_childPack_2_0, verified_childPack_2_2, verified_childPack_2_4, verified_childPack_2_6, verified_childPack_2_8, verified_childPack_2_10, verified_childPack_2_12, verified_childPack_2_14, verified_childPack_2_16, verified_childPack_2_18, verified_childPack_2_20, verified_childPack_2_22, verified_childPack_2_24, verified_childPack_2_26, verified_childPack_2_28, verified_childPack_2_30, verified_childPack_2_32, verified_childPack_2_34, verified_childPack_2_36, verified_childPack_2_38, verified_childPack_2_40, True.intro⟩

lemma missedGoal_2 : isGoalW target stalledParent_2.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_2 :
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard
      (8+3) stalledParent_2.1 stalledParent_2.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8
    stalledParent_2 missedGoal_2 children_done_2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_2 : batchCompute 11 (packetGroup_0.getD 2 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_0.getD 2 (false,0,0,0)) stalledParent_2 rfl rfl parentResult_2

end PEqualNP.Lease125030FastLower.FirstOmitOne
