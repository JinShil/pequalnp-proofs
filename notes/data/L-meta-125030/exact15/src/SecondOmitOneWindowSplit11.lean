import SecondOmitOneSplitData
import AllCheckedCertificates

namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def rejectChild_11 (c : Bool × St) : Bool :=
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_11_0 : ((restart_11.drop 0).take 1).all rejectChild_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_11_1 : ((restart_11.drop 1).take 1).all rejectChild_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_11_2 : ((restart_11.drop 2).take 1).all rejectChild_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_11_3 : ((restart_11.drop 3).take 1).all rejectChild_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_11_4 : ((restart_11.drop 4).take 1).all rejectChild_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_11_5 : ((restart_11.drop 5).take 1).all rejectChild_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_11_6 : ((restart_11.drop 6).take 1).all rejectChild_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_11_7 : ((restart_11.drop 7).take 1).all rejectChild_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_11_8 : ((restart_11.drop 8).take 1).all rejectChild_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_11_9 : ((restart_11.drop 9).take 1).all rejectChild_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_11_10 : ((restart_11.drop 10).take 1).all rejectChild_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_11_11 : ((restart_11.drop 11).take 1).all rejectChild_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_11_12 : ((restart_11.drop 12).take 1).all rejectChild_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_11_13 : ((restart_11.drop 13).take 1).all rejectChild_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_11_14 : ((restart_11.drop 14).take 1).all rejectChild_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_11_15 : ((restart_11.drop 15).take 1).all rejectChild_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_11_16 : ((restart_11.drop 16).take 1).all rejectChild_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_11_17 : ((restart_11.drop 17).take 1).all rejectChild_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_11_18 : ((restart_11.drop 18).take 1).all rejectChild_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_11_19 : ((restart_11.drop 19).take 1).all rejectChild_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exhausted_11 : (restart_11.drop 20).all rejectChild_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma childReplays_11 : restart_11.all rejectChild_11 = true :=
  all_next restart_11 rejectChild_11 0 1 window_11_0 (
  all_next restart_11 rejectChild_11 1 1 window_11_1 (
  all_next restart_11 rejectChild_11 2 1 window_11_2 (
  all_next restart_11 rejectChild_11 3 1 window_11_3 (
  all_next restart_11 rejectChild_11 4 1 window_11_4 (
  all_next restart_11 rejectChild_11 5 1 window_11_5 (
  all_next restart_11 rejectChild_11 6 1 window_11_6 (
  all_next restart_11 rejectChild_11 7 1 window_11_7 (
  all_next restart_11 rejectChild_11 8 1 window_11_8 (
  all_next restart_11 rejectChild_11 9 1 window_11_9 (
  all_next restart_11 rejectChild_11 10 1 window_11_10 (
  all_next restart_11 rejectChild_11 11 1 window_11_11 (
  all_next restart_11 rejectChild_11 12 1 window_11_12 (
  all_next restart_11 rejectChild_11 13 1 window_11_13 (
  all_next restart_11 rejectChild_11 14 1 window_11_14 (
  all_next restart_11 rejectChild_11 15 1 window_11_15 (
  all_next restart_11 rejectChild_11 16 1 window_11_16 (
  all_next restart_11 rejectChild_11 17 1 window_11_17 (
  all_next restart_11 rejectChild_11 18 1 window_11_18 (
  all_next restart_11 rejectChild_11 19 1 window_11_19 (
  exhausted_11))))))))))))))))))))

lemma wrongOutput_11 : isGoalW target stalledParent_11.2.ws = false :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma refutedFrame_11 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_11.1 stalledParent_11.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_11 wrongOutput_11 childReplays_11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_11 : batchCompute 11 (packetGroup_2.getD 1 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_2.getD 1 (false,0,0,0)) stalledParent_11 rfl rfl refutedFrame_11

end PEqualNP.Lease125030FastLower.SecondOmitOne
