import AllCheckedCertificates
import PlainOneSplitReplay223Leaf0
import PlainOneSplitReplay223Leaf1
import PlainOneSplitReplay223Leaf2
import PlainOneSplitReplay223Leaf3
import PlainOneSplitReplay223Leaf4
import PlainOneSplitReplay223Leaf5
import PlainOneSplitReplay223Leaf6
import PlainOneSplitReplay223Leaf7
import PlainOneSplitReplay223Leaf8
import PlainOneSplitReplay223Leaf9
import PlainOneSplitReplay223Leaf10
import PlainOneSplitReplay223Leaf11
import PlainOneSplitReplay223Leaf12
import PlainOneSplitReplay223Leaf13
import PlainOneSplitReplay223Leaf14
import PlainOneSplitReplay223Leaf15
import PlainOneSplitReplay223Leaf16
import PlainOneSplitReplay223Leaf17
import PlainOneSplitReplay223Leaf18
import PlainOneSplitReplay223Leaf19
import PlainOneSplitReplay223Leaf20
import PlainOneSplitReplay223Leaf21
import PlainOneSplitReplay223Leaf22
import PlainOneSplitReplay223Leaf23
import PlainOneSplitReplay223Leaf24
import PlainOneSplitReplay223Leaf25
import PlainOneSplitReplay223Leaf26
import PlainOneSplitReplay223Leaf27
import PlainOneSplitReplay223Leaf28
import PlainOneSplitReplay223Leaf29
import PlainOneSplitReplay223Leaf30
import PlainOneSplitReplay223Leaf31
import PlainOneSplitReplay223Leaf32
import PlainOneSplitReplay223Leaf33
import PlainOneSplitReplay223Leaf34
import PlainOneSplitReplay223Leaf35
import PlainOneSplitReplay223Leaf36
import PlainOneSplitReplay223Leaf37
import PlainOneSplitReplay223Leaf38
import PlainOneSplitReplay223Leaf39
import PlainOneSplitReplay223Leaf40
import PlainOneSplitReplay223Leaf41
import PlainOneSplitReplay223Leaf42
import PlainOneSplitReplay223Leaf43
import PlainOneSplitReplay223Leaf44
namespace PEqualNP.Lease125030FastLower.PlainOne
open PEqualNP.Lease125030FastLower

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_223 : restart_223.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard (7+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_223 (fun c => !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard (7+2) c.1 c.2)
    childReject_223 (fun _ => rfl) childGroups_223 child_frontier_223
    ⟨verified_childPack_223_0, verified_childPack_223_1, verified_childPack_223_2, verified_childPack_223_3, verified_childPack_223_4, verified_childPack_223_5, verified_childPack_223_6, verified_childPack_223_7, verified_childPack_223_8, verified_childPack_223_9, verified_childPack_223_10, verified_childPack_223_11, verified_childPack_223_12, verified_childPack_223_13, verified_childPack_223_14, verified_childPack_223_15, verified_childPack_223_16, verified_childPack_223_17, verified_childPack_223_18, verified_childPack_223_19, verified_childPack_223_20, verified_childPack_223_21, verified_childPack_223_22, verified_childPack_223_23, verified_childPack_223_24, verified_childPack_223_25, verified_childPack_223_26, verified_childPack_223_27, verified_childPack_223_28, verified_childPack_223_29, verified_childPack_223_30, verified_childPack_223_31, verified_childPack_223_32, verified_childPack_223_33, verified_childPack_223_34, verified_childPack_223_35, verified_childPack_223_36, verified_childPack_223_37, verified_childPack_223_38, verified_childPack_223_39, verified_childPack_223_40, verified_childPack_223_41, verified_childPack_223_42, verified_childPack_223_43, verified_childPack_223_44, True.intro⟩

lemma missedGoal_223 : isGoalW target stalledParent_223.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_223 :
    !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard
      (7+3) stalledParent_223.1 stalledParent_223.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 7
    stalledParent_223 missedGoal_223 children_done_223

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_223 : batchCompute 10 (packetGroup_44.getD 3 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard)
    (fun _ _ => rfl) 10 (7+3) (packetGroup_44.getD 3 (false,0,0,0)) stalledParent_223 rfl rfl parentResult_223

end PEqualNP.Lease125030FastLower.PlainOne
