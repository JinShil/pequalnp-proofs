import AllCheckedCertificates
import PlainOneSplitReplay215Leaf0
import PlainOneSplitReplay215Leaf1
import PlainOneSplitReplay215Leaf2
import PlainOneSplitReplay215Leaf3
import PlainOneSplitReplay215Leaf4
import PlainOneSplitReplay215Leaf5
import PlainOneSplitReplay215Leaf6
import PlainOneSplitReplay215Leaf7
import PlainOneSplitReplay215Leaf8
import PlainOneSplitReplay215Leaf9
import PlainOneSplitReplay215Leaf10
import PlainOneSplitReplay215Leaf11
import PlainOneSplitReplay215Leaf12
import PlainOneSplitReplay215Leaf13
import PlainOneSplitReplay215Leaf14
import PlainOneSplitReplay215Leaf15
import PlainOneSplitReplay215Leaf16
import PlainOneSplitReplay215Leaf17
import PlainOneSplitReplay215Leaf18
import PlainOneSplitReplay215Leaf19
import PlainOneSplitReplay215Leaf20
import PlainOneSplitReplay215Leaf21
import PlainOneSplitReplay215Leaf22
import PlainOneSplitReplay215Leaf23
import PlainOneSplitReplay215Leaf24
import PlainOneSplitReplay215Leaf25
import PlainOneSplitReplay215Leaf26
import PlainOneSplitReplay215Leaf27
import PlainOneSplitReplay215Leaf28
import PlainOneSplitReplay215Leaf29
import PlainOneSplitReplay215Leaf30
import PlainOneSplitReplay215Leaf31
import PlainOneSplitReplay215Leaf32
import PlainOneSplitReplay215Leaf33
import PlainOneSplitReplay215Leaf34
import PlainOneSplitReplay215Leaf35
import PlainOneSplitReplay215Leaf36
import PlainOneSplitReplay215Leaf37
import PlainOneSplitReplay215Leaf38
namespace PEqualNP.Lease125030FastLower.PlainOne
open PEqualNP.Lease125030FastLower

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_215 : restart_215.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard (7+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_215 (fun c => !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard (7+2) c.1 c.2)
    childReject_215 (fun _ => rfl) childGroups_215 child_frontier_215
    ⟨verified_childPack_215_0, verified_childPack_215_1, verified_childPack_215_2, verified_childPack_215_3, verified_childPack_215_4, verified_childPack_215_5, verified_childPack_215_6, verified_childPack_215_7, verified_childPack_215_8, verified_childPack_215_9, verified_childPack_215_10, verified_childPack_215_11, verified_childPack_215_12, verified_childPack_215_13, verified_childPack_215_14, verified_childPack_215_15, verified_childPack_215_16, verified_childPack_215_17, verified_childPack_215_18, verified_childPack_215_19, verified_childPack_215_20, verified_childPack_215_21, verified_childPack_215_22, verified_childPack_215_23, verified_childPack_215_24, verified_childPack_215_25, verified_childPack_215_26, verified_childPack_215_27, verified_childPack_215_28, verified_childPack_215_29, verified_childPack_215_30, verified_childPack_215_31, verified_childPack_215_32, verified_childPack_215_33, verified_childPack_215_34, verified_childPack_215_35, verified_childPack_215_36, verified_childPack_215_37, verified_childPack_215_38, True.intro⟩

lemma missedGoal_215 : isGoalW target stalledParent_215.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_215 :
    !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard
      (7+3) stalledParent_215.1 stalledParent_215.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 7
    stalledParent_215 missedGoal_215 children_done_215

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_215 : batchCompute 10 (packetGroup_43.getD 0 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard)
    (fun _ _ => rfl) 10 (7+3) (packetGroup_43.getD 0 (false,0,0,0)) stalledParent_215 rfl rfl parentResult_215

end PEqualNP.Lease125030FastLower.PlainOne
