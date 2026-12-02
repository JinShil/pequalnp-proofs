import SecondOmitOneSplitData
import AllCheckedCertificates

namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def rejectChild_72 (c : Bool × St) : Bool :=
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_72_0 : ((restart_72.drop 0).take 1).all rejectChild_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_72_1 : ((restart_72.drop 1).take 1).all rejectChild_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_72_2 : ((restart_72.drop 2).take 1).all rejectChild_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_72_3 : ((restart_72.drop 3).take 1).all rejectChild_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_72_4 : ((restart_72.drop 4).take 1).all rejectChild_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_72_5 : ((restart_72.drop 5).take 1).all rejectChild_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_72_6 : ((restart_72.drop 6).take 1).all rejectChild_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_72_7 : ((restart_72.drop 7).take 1).all rejectChild_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_72_8 : ((restart_72.drop 8).take 1).all rejectChild_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_72_9 : ((restart_72.drop 9).take 1).all rejectChild_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_72_10 : ((restart_72.drop 10).take 1).all rejectChild_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_72_11 : ((restart_72.drop 11).take 1).all rejectChild_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_72_12 : ((restart_72.drop 12).take 1).all rejectChild_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_72_13 : ((restart_72.drop 13).take 1).all rejectChild_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_72_14 : ((restart_72.drop 14).take 1).all rejectChild_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_72_15 : ((restart_72.drop 15).take 1).all rejectChild_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_72_16 : ((restart_72.drop 16).take 1).all rejectChild_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_72_17 : ((restart_72.drop 17).take 1).all rejectChild_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_72_18 : ((restart_72.drop 18).take 1).all rejectChild_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_72_19 : ((restart_72.drop 19).take 1).all rejectChild_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_72_20 : ((restart_72.drop 20).take 1).all rejectChild_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_72_21 : ((restart_72.drop 21).take 1).all rejectChild_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_72_22 : ((restart_72.drop 22).take 1).all rejectChild_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_72_23 : ((restart_72.drop 23).take 1).all rejectChild_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_72_24 : ((restart_72.drop 24).take 1).all rejectChild_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exhausted_72 : (restart_72.drop 25).all rejectChild_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma childReplays_72 : restart_72.all rejectChild_72 = true :=
  all_next restart_72 rejectChild_72 0 1 window_72_0 (
  all_next restart_72 rejectChild_72 1 1 window_72_1 (
  all_next restart_72 rejectChild_72 2 1 window_72_2 (
  all_next restart_72 rejectChild_72 3 1 window_72_3 (
  all_next restart_72 rejectChild_72 4 1 window_72_4 (
  all_next restart_72 rejectChild_72 5 1 window_72_5 (
  all_next restart_72 rejectChild_72 6 1 window_72_6 (
  all_next restart_72 rejectChild_72 7 1 window_72_7 (
  all_next restart_72 rejectChild_72 8 1 window_72_8 (
  all_next restart_72 rejectChild_72 9 1 window_72_9 (
  all_next restart_72 rejectChild_72 10 1 window_72_10 (
  all_next restart_72 rejectChild_72 11 1 window_72_11 (
  all_next restart_72 rejectChild_72 12 1 window_72_12 (
  all_next restart_72 rejectChild_72 13 1 window_72_13 (
  all_next restart_72 rejectChild_72 14 1 window_72_14 (
  all_next restart_72 rejectChild_72 15 1 window_72_15 (
  all_next restart_72 rejectChild_72 16 1 window_72_16 (
  all_next restart_72 rejectChild_72 17 1 window_72_17 (
  all_next restart_72 rejectChild_72 18 1 window_72_18 (
  all_next restart_72 rejectChild_72 19 1 window_72_19 (
  all_next restart_72 rejectChild_72 20 1 window_72_20 (
  all_next restart_72 rejectChild_72 21 1 window_72_21 (
  all_next restart_72 rejectChild_72 22 1 window_72_22 (
  all_next restart_72 rejectChild_72 23 1 window_72_23 (
  all_next restart_72 rejectChild_72 24 1 window_72_24 (
  exhausted_72)))))))))))))))))))))))))

lemma wrongOutput_72 : isGoalW target stalledParent_72.2.ws = false :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma refutedFrame_72 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_72.1 stalledParent_72.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_72 wrongOutput_72 childReplays_72

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_72 : batchCompute 11 (packetGroup_14.getD 2 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_14.getD 2 (false,0,0,0)) stalledParent_72 rfl rfl refutedFrame_72

end PEqualNP.Lease125030FastLower.SecondOmitOne
