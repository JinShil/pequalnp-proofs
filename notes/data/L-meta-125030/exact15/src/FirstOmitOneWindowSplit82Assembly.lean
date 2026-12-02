import FirstOmitOneWindowSplit82Piece0
import FirstOmitOneWindowSplit82Piece8
import FirstOmitOneWindowSplit82Piece16
import FirstOmitOneWindowSplit82Piece24
import FirstOmitOneWindowSplit82Piece32
import FirstOmitOneWindowSplit82Piece40

namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exhausted_82 : (restart_82.drop 48).all rejectChild_82 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma childReplays_82 : restart_82.all rejectChild_82 = true :=
  all_next restart_82 rejectChild_82 0 1 window_82_0 (
  all_next restart_82 rejectChild_82 1 1 window_82_1 (
  all_next restart_82 rejectChild_82 2 1 window_82_2 (
  all_next restart_82 rejectChild_82 3 1 window_82_3 (
  all_next restart_82 rejectChild_82 4 1 window_82_4 (
  all_next restart_82 rejectChild_82 5 1 window_82_5 (
  all_next restart_82 rejectChild_82 6 1 window_82_6 (
  all_next restart_82 rejectChild_82 7 1 window_82_7 (
  all_next restart_82 rejectChild_82 8 1 window_82_8 (
  all_next restart_82 rejectChild_82 9 1 window_82_9 (
  all_next restart_82 rejectChild_82 10 1 window_82_10 (
  all_next restart_82 rejectChild_82 11 1 window_82_11 (
  all_next restart_82 rejectChild_82 12 1 window_82_12 (
  all_next restart_82 rejectChild_82 13 1 window_82_13 (
  all_next restart_82 rejectChild_82 14 1 window_82_14 (
  all_next restart_82 rejectChild_82 15 1 window_82_15 (
  all_next restart_82 rejectChild_82 16 1 window_82_16 (
  all_next restart_82 rejectChild_82 17 1 window_82_17 (
  all_next restart_82 rejectChild_82 18 1 window_82_18 (
  all_next restart_82 rejectChild_82 19 1 window_82_19 (
  all_next restart_82 rejectChild_82 20 1 window_82_20 (
  all_next restart_82 rejectChild_82 21 1 window_82_21 (
  all_next restart_82 rejectChild_82 22 1 window_82_22 (
  all_next restart_82 rejectChild_82 23 1 window_82_23 (
  all_next restart_82 rejectChild_82 24 1 window_82_24 (
  all_next restart_82 rejectChild_82 25 1 window_82_25 (
  all_next restart_82 rejectChild_82 26 1 window_82_26 (
  all_next restart_82 rejectChild_82 27 1 window_82_27 (
  all_next restart_82 rejectChild_82 28 1 window_82_28 (
  all_next restart_82 rejectChild_82 29 1 window_82_29 (
  all_next restart_82 rejectChild_82 30 1 window_82_30 (
  all_next restart_82 rejectChild_82 31 1 window_82_31 (
  all_next restart_82 rejectChild_82 32 1 window_82_32 (
  all_next restart_82 rejectChild_82 33 1 window_82_33 (
  all_next restart_82 rejectChild_82 34 1 window_82_34 (
  all_next restart_82 rejectChild_82 35 1 window_82_35 (
  all_next restart_82 rejectChild_82 36 1 window_82_36 (
  all_next restart_82 rejectChild_82 37 1 window_82_37 (
  all_next restart_82 rejectChild_82 38 1 window_82_38 (
  all_next restart_82 rejectChild_82 39 1 window_82_39 (
  all_next restart_82 rejectChild_82 40 1 window_82_40 (
  all_next restart_82 rejectChild_82 41 1 window_82_41 (
  all_next restart_82 rejectChild_82 42 1 window_82_42 (
  all_next restart_82 rejectChild_82 43 1 window_82_43 (
  all_next restart_82 rejectChild_82 44 1 window_82_44 (
  all_next restart_82 rejectChild_82 45 1 window_82_45 (
  all_next restart_82 rejectChild_82 46 1 window_82_46 (
  all_next restart_82 rejectChild_82 47 1 window_82_47 (
  exhausted_82))))))))))))))))))))))))))))))))))))))))))))))))

lemma wrongOutput_82 : isGoalW target stalledParent_82.2.ws = false :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma refutedFrame_82 :
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard
      (8+3) stalledParent_82.1 stalledParent_82.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8
    stalledParent_82 wrongOutput_82 childReplays_82

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_82 : batchCompute 11 (packetGroup_16.getD 2 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_16.getD 2 (false,0,0,0)) stalledParent_82 rfl rfl refutedFrame_82

end PEqualNP.Lease125030FastLower.FirstOmitOne
