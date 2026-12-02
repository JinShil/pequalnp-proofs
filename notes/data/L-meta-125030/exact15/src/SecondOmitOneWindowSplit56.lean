import SecondOmitOneSplitData
import AllCheckedCertificates

namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def rejectChild_56 (c : Bool × St) : Bool :=
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_56_0 : ((restart_56.drop 0).take 1).all rejectChild_56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_56_1 : ((restart_56.drop 1).take 1).all rejectChild_56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_56_2 : ((restart_56.drop 2).take 1).all rejectChild_56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_56_3 : ((restart_56.drop 3).take 1).all rejectChild_56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_56_4 : ((restart_56.drop 4).take 1).all rejectChild_56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_56_5 : ((restart_56.drop 5).take 1).all rejectChild_56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_56_6 : ((restart_56.drop 6).take 1).all rejectChild_56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_56_7 : ((restart_56.drop 7).take 1).all rejectChild_56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_56_8 : ((restart_56.drop 8).take 1).all rejectChild_56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_56_9 : ((restart_56.drop 9).take 1).all rejectChild_56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_56_10 : ((restart_56.drop 10).take 1).all rejectChild_56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_56_11 : ((restart_56.drop 11).take 1).all rejectChild_56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_56_12 : ((restart_56.drop 12).take 1).all rejectChild_56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_56_13 : ((restart_56.drop 13).take 1).all rejectChild_56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_56_14 : ((restart_56.drop 14).take 1).all rejectChild_56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_56_15 : ((restart_56.drop 15).take 1).all rejectChild_56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_56_16 : ((restart_56.drop 16).take 1).all rejectChild_56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_56_17 : ((restart_56.drop 17).take 1).all rejectChild_56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_56_18 : ((restart_56.drop 18).take 1).all rejectChild_56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_56_19 : ((restart_56.drop 19).take 1).all rejectChild_56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_56_20 : ((restart_56.drop 20).take 1).all rejectChild_56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_56_21 : ((restart_56.drop 21).take 1).all rejectChild_56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_56_22 : ((restart_56.drop 22).take 1).all rejectChild_56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_56_23 : ((restart_56.drop 23).take 1).all rejectChild_56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_56_24 : ((restart_56.drop 24).take 1).all rejectChild_56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exhausted_56 : (restart_56.drop 25).all rejectChild_56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma childReplays_56 : restart_56.all rejectChild_56 = true :=
  all_next restart_56 rejectChild_56 0 1 window_56_0 (
  all_next restart_56 rejectChild_56 1 1 window_56_1 (
  all_next restart_56 rejectChild_56 2 1 window_56_2 (
  all_next restart_56 rejectChild_56 3 1 window_56_3 (
  all_next restart_56 rejectChild_56 4 1 window_56_4 (
  all_next restart_56 rejectChild_56 5 1 window_56_5 (
  all_next restart_56 rejectChild_56 6 1 window_56_6 (
  all_next restart_56 rejectChild_56 7 1 window_56_7 (
  all_next restart_56 rejectChild_56 8 1 window_56_8 (
  all_next restart_56 rejectChild_56 9 1 window_56_9 (
  all_next restart_56 rejectChild_56 10 1 window_56_10 (
  all_next restart_56 rejectChild_56 11 1 window_56_11 (
  all_next restart_56 rejectChild_56 12 1 window_56_12 (
  all_next restart_56 rejectChild_56 13 1 window_56_13 (
  all_next restart_56 rejectChild_56 14 1 window_56_14 (
  all_next restart_56 rejectChild_56 15 1 window_56_15 (
  all_next restart_56 rejectChild_56 16 1 window_56_16 (
  all_next restart_56 rejectChild_56 17 1 window_56_17 (
  all_next restart_56 rejectChild_56 18 1 window_56_18 (
  all_next restart_56 rejectChild_56 19 1 window_56_19 (
  all_next restart_56 rejectChild_56 20 1 window_56_20 (
  all_next restart_56 rejectChild_56 21 1 window_56_21 (
  all_next restart_56 rejectChild_56 22 1 window_56_22 (
  all_next restart_56 rejectChild_56 23 1 window_56_23 (
  all_next restart_56 rejectChild_56 24 1 window_56_24 (
  exhausted_56)))))))))))))))))))))))))

lemma wrongOutput_56 : isGoalW target stalledParent_56.2.ws = false :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma refutedFrame_56 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_56.1 stalledParent_56.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_56 wrongOutput_56 childReplays_56

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_56 : batchCompute 11 (packetGroup_11.getD 1 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_11.getD 1 (false,0,0,0)) stalledParent_56 rfl rfl refutedFrame_56

end PEqualNP.Lease125030FastLower.SecondOmitOne
