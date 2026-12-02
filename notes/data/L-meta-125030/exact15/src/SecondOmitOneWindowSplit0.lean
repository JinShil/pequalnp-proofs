import SecondOmitOneSplitData
import AllCheckedCertificates

namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def rejectChild_0 (c : Bool × St) : Bool :=
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_0_0 : ((restart_0.drop 0).take 2).all rejectChild_0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_0_2 : ((restart_0.drop 2).take 2).all rejectChild_0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_0_4 : ((restart_0.drop 4).take 2).all rejectChild_0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_0_6 : ((restart_0.drop 6).take 2).all rejectChild_0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_0_8 : ((restart_0.drop 8).take 2).all rejectChild_0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_0_10 : ((restart_0.drop 10).take 2).all rejectChild_0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_0_12 : ((restart_0.drop 12).take 2).all rejectChild_0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_0_14 : ((restart_0.drop 14).take 2).all rejectChild_0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_0_16 : ((restart_0.drop 16).take 2).all rejectChild_0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_0_18 : ((restart_0.drop 18).take 2).all rejectChild_0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_0_20 : ((restart_0.drop 20).take 2).all rejectChild_0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma window_0_22 : ((restart_0.drop 22).take 2).all rejectChild_0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exhausted_0 : (restart_0.drop 24).all rejectChild_0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma childReplays_0 : restart_0.all rejectChild_0 = true :=
  all_next restart_0 rejectChild_0 0 2 window_0_0 (
  all_next restart_0 rejectChild_0 2 2 window_0_2 (
  all_next restart_0 rejectChild_0 4 2 window_0_4 (
  all_next restart_0 rejectChild_0 6 2 window_0_6 (
  all_next restart_0 rejectChild_0 8 2 window_0_8 (
  all_next restart_0 rejectChild_0 10 2 window_0_10 (
  all_next restart_0 rejectChild_0 12 2 window_0_12 (
  all_next restart_0 rejectChild_0 14 2 window_0_14 (
  all_next restart_0 rejectChild_0 16 2 window_0_16 (
  all_next restart_0 rejectChild_0 18 2 window_0_18 (
  all_next restart_0 rejectChild_0 20 2 window_0_20 (
  all_next restart_0 rejectChild_0 22 2 window_0_22 (
  exhausted_0))))))))))))

lemma wrongOutput_0 : isGoalW target stalledParent_0.2.ws = false :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma refutedFrame_0 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_0.1 stalledParent_0.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_0 wrongOutput_0 childReplays_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_0 : batchCompute 11 (packetGroup_0.getD 0 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_0.getD 0 (false,0,0,0)) stalledParent_0 rfl rfl refutedFrame_0

end PEqualNP.Lease125030FastLower.SecondOmitOne
