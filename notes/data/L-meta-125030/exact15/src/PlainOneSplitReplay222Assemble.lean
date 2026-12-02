import AllCheckedCertificates
import PlainOneSplitReplay222Leaf0
import PlainOneSplitReplay222Leaf1
import PlainOneSplitReplay222Leaf2
import PlainOneSplitReplay222Leaf3
import PlainOneSplitReplay222Leaf4
import PlainOneSplitReplay222Leaf5
import PlainOneSplitReplay222Leaf6
import PlainOneSplitReplay222Leaf7
import PlainOneSplitReplay222Leaf8
import PlainOneSplitReplay222Leaf9
import PlainOneSplitReplay222Leaf10
import PlainOneSplitReplay222Leaf11
import PlainOneSplitReplay222Leaf12
import PlainOneSplitReplay222Leaf13
import PlainOneSplitReplay222Leaf14
import PlainOneSplitReplay222Leaf15
import PlainOneSplitReplay222Leaf16
import PlainOneSplitReplay222Leaf17
import PlainOneSplitReplay222Leaf18
import PlainOneSplitReplay222Leaf19
import PlainOneSplitReplay222Leaf20
import PlainOneSplitReplay222Leaf21
import PlainOneSplitReplay222Leaf22
import PlainOneSplitReplay222Leaf23
import PlainOneSplitReplay222Leaf24
import PlainOneSplitReplay222Leaf25
import PlainOneSplitReplay222Leaf26
import PlainOneSplitReplay222Leaf27
import PlainOneSplitReplay222Leaf28
import PlainOneSplitReplay222Leaf29
import PlainOneSplitReplay222Leaf30
import PlainOneSplitReplay222Leaf31
import PlainOneSplitReplay222Leaf32
import PlainOneSplitReplay222Leaf33
import PlainOneSplitReplay222Leaf34
import PlainOneSplitReplay222Leaf35
import PlainOneSplitReplay222Leaf36
import PlainOneSplitReplay222Leaf37
import PlainOneSplitReplay222Leaf38
namespace PEqualNP.Lease125030FastLower.PlainOne
open PEqualNP.Lease125030FastLower

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma children_done_222 : restart_222.all (fun c =>
    !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard (7+2) c.1 c.2) = true :=
  fromSpecifiedGroups restore_222 (fun c => !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard (7+2) c.1 c.2)
    childReject_222 (fun _ => rfl) childGroups_222 child_frontier_222
    ⟨verified_childPack_222_0, verified_childPack_222_1, verified_childPack_222_2, verified_childPack_222_3, verified_childPack_222_4, verified_childPack_222_5, verified_childPack_222_6, verified_childPack_222_7, verified_childPack_222_8, verified_childPack_222_9, verified_childPack_222_10, verified_childPack_222_11, verified_childPack_222_12, verified_childPack_222_13, verified_childPack_222_14, verified_childPack_222_15, verified_childPack_222_16, verified_childPack_222_17, verified_childPack_222_18, verified_childPack_222_19, verified_childPack_222_20, verified_childPack_222_21, verified_childPack_222_22, verified_childPack_222_23, verified_childPack_222_24, verified_childPack_222_25, verified_childPack_222_26, verified_childPack_222_27, verified_childPack_222_28, verified_childPack_222_29, verified_childPack_222_30, verified_childPack_222_31, verified_childPack_222_32, verified_childPack_222_33, verified_childPack_222_34, verified_childPack_222_35, verified_childPack_222_36, verified_childPack_222_37, verified_childPack_222_38, True.intro⟩

lemma missedGoal_222 : isGoalW target stalledParent_222.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma parentResult_222 :
    !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard
      (7+3) stalledParent_222.1 stalledParent_222.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 7
    stalledParent_222 missedGoal_222 children_done_222

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_222 : batchCompute 10 (packetGroup_44.getD 2 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard)
    (fun _ _ => rfl) 10 (7+3) (packetGroup_44.getD 2 (false,0,0,0)) stalledParent_222 rfl rfl parentResult_222

end PEqualNP.Lease125030FastLower.PlainOne
