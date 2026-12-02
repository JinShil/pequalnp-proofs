import SecondOmitOneSplitData
import NestedReplayTools

namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def rejectChild_67 (c : Bool × St) : Bool :=
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2

def fallback_67_14 : Bool × St := (false, ⟨0, 0, []⟩)
def subframe_67_14 := restart_67.getD 14 fallback_67_14
def submoves_67_14 := refinedMoves frozenInputs frozenBanks lanes 12 12 cell pairBits guard (7+2) subframe_67_14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_67_0 : ((restart_67.drop 0).take 1).all rejectChild_67 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_67_1 : ((restart_67.drop 1).take 1).all rejectChild_67 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_67_2 : ((restart_67.drop 2).take 1).all rejectChild_67 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_67_3 : ((restart_67.drop 3).take 1).all rejectChild_67 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_67_4 : ((restart_67.drop 4).take 1).all rejectChild_67 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_67_5 : ((restart_67.drop 5).take 1).all rejectChild_67 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_67_6 : ((restart_67.drop 6).take 1).all rejectChild_67 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_67_7 : ((restart_67.drop 7).take 1).all rejectChild_67 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_67_8 : ((restart_67.drop 8).take 1).all rejectChild_67 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_67_9 : ((restart_67.drop 9).take 1).all rejectChild_67 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_67_10 : ((restart_67.drop 10).take 1).all rejectChild_67 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_67_11 : ((restart_67.drop 11).take 1).all rejectChild_67 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_67_12 : ((restart_67.drop 12).take 1).all rejectChild_67 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_67_13 : ((restart_67.drop 13).take 1).all rejectChild_67 = true := by decide +kernel

def rejectDetail_67_14 (c : Bool × St) : Bool := !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (7+2) c.1 c.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bridge_67_14 :
    ((restart_67.drop 14).take 1) = [subframe_67_14] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_67_14_0 : ((submoves_67_14.drop 0).take 2).all rejectDetail_67_14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_67_14_2 : ((submoves_67_14.drop 2).take 2).all rejectDetail_67_14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_67_14_4 : ((submoves_67_14.drop 4).take 2).all rejectDetail_67_14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_67_14_6 : ((submoves_67_14.drop 6).take 2).all rejectDetail_67_14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_67_14_8 : ((submoves_67_14.drop 8).take 2).all rejectDetail_67_14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_67_14_10 : ((submoves_67_14.drop 10).take 2).all rejectDetail_67_14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_67_14_12 : ((submoves_67_14.drop 12).take 2).all rejectDetail_67_14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_67_14_14 : ((submoves_67_14.drop 14).take 2).all rejectDetail_67_14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_67_14_16 : ((submoves_67_14.drop 16).take 2).all rejectDetail_67_14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_67_14_18 : ((submoves_67_14.drop 18).take 2).all rejectDetail_67_14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_67_14_20 : ((submoves_67_14.drop 20).take 2).all rejectDetail_67_14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_67_14_22 : ((submoves_67_14.drop 22).take 2).all rejectDetail_67_14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_67_14_24 : ((submoves_67_14.drop 24).take 2).all rejectDetail_67_14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_67_14_26 : ((submoves_67_14.drop 26).take 2).all rejectDetail_67_14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma end_67_14 : (submoves_67_14.drop 28).all rejectDetail_67_14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma done_67_14 : submoves_67_14.all rejectDetail_67_14 = true :=
  all_next submoves_67_14 rejectDetail_67_14 0 2 d_67_14_0 (
  all_next submoves_67_14 rejectDetail_67_14 2 2 d_67_14_2 (
  all_next submoves_67_14 rejectDetail_67_14 4 2 d_67_14_4 (
  all_next submoves_67_14 rejectDetail_67_14 6 2 d_67_14_6 (
  all_next submoves_67_14 rejectDetail_67_14 8 2 d_67_14_8 (
  all_next submoves_67_14 rejectDetail_67_14 10 2 d_67_14_10 (
  all_next submoves_67_14 rejectDetail_67_14 12 2 d_67_14_12 (
  all_next submoves_67_14 rejectDetail_67_14 14 2 d_67_14_14 (
  all_next submoves_67_14 rejectDetail_67_14 16 2 d_67_14_16 (
  all_next submoves_67_14 rejectDetail_67_14 18 2 d_67_14_18 (
  all_next submoves_67_14 rejectDetail_67_14 20 2 d_67_14_20 (
  all_next submoves_67_14 rejectDetail_67_14 22 2 d_67_14_22 (
  all_next submoves_67_14 rejectDetail_67_14 24 2 d_67_14_24 (
  all_next submoves_67_14 rejectDetail_67_14 26 2 d_67_14_26 (
  end_67_14))))))))))))))

lemma miss_67_14 : isGoalW target subframe_67_14.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finished_67_14 : !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (7+3) subframe_67_14.1 subframe_67_14.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12
    cell target neg pairBits guard 7 subframe_67_14 miss_67_14 done_67_14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_67_14 : ((restart_67.drop 14).take 1).all rejectChild_67 = true :=
  listSingletonCertified _ _ _ bridge_67_14
    (resultAtBudget (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard) (7+3) (8+2) subframe_67_14 rfl finished_67_14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_67_15 : ((restart_67.drop 15).take 1).all rejectChild_67 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_67_16 : ((restart_67.drop 16).take 1).all rejectChild_67 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_67_17 : ((restart_67.drop 17).take 1).all rejectChild_67 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_67_18 : ((restart_67.drop 18).take 1).all rejectChild_67 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_67_19 : ((restart_67.drop 19).take 1).all rejectChild_67 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_67_20 : ((restart_67.drop 20).take 1).all rejectChild_67 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_67_21 : ((restart_67.drop 21).take 1).all rejectChild_67 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_67_22 : ((restart_67.drop 22).take 1).all rejectChild_67 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_67_23 : ((restart_67.drop 23).take 1).all rejectChild_67 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_67_24 : ((restart_67.drop 24).take 1).all rejectChild_67 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exhausted_67 : (restart_67.drop 25).all rejectChild_67 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma childReplays_67 : restart_67.all rejectChild_67 = true :=
  all_next restart_67 rejectChild_67 0 1 window_67_0 (
  all_next restart_67 rejectChild_67 1 1 window_67_1 (
  all_next restart_67 rejectChild_67 2 1 window_67_2 (
  all_next restart_67 rejectChild_67 3 1 window_67_3 (
  all_next restart_67 rejectChild_67 4 1 window_67_4 (
  all_next restart_67 rejectChild_67 5 1 window_67_5 (
  all_next restart_67 rejectChild_67 6 1 window_67_6 (
  all_next restart_67 rejectChild_67 7 1 window_67_7 (
  all_next restart_67 rejectChild_67 8 1 window_67_8 (
  all_next restart_67 rejectChild_67 9 1 window_67_9 (
  all_next restart_67 rejectChild_67 10 1 window_67_10 (
  all_next restart_67 rejectChild_67 11 1 window_67_11 (
  all_next restart_67 rejectChild_67 12 1 window_67_12 (
  all_next restart_67 rejectChild_67 13 1 window_67_13 (
  all_next restart_67 rejectChild_67 14 1 window_67_14 (
  all_next restart_67 rejectChild_67 15 1 window_67_15 (
  all_next restart_67 rejectChild_67 16 1 window_67_16 (
  all_next restart_67 rejectChild_67 17 1 window_67_17 (
  all_next restart_67 rejectChild_67 18 1 window_67_18 (
  all_next restart_67 rejectChild_67 19 1 window_67_19 (
  all_next restart_67 rejectChild_67 20 1 window_67_20 (
  all_next restart_67 rejectChild_67 21 1 window_67_21 (
  all_next restart_67 rejectChild_67 22 1 window_67_22 (
  all_next restart_67 rejectChild_67 23 1 window_67_23 (
  all_next restart_67 rejectChild_67 24 1 window_67_24 (
  exhausted_67)))))))))))))))))))))))))

lemma wrongOutput_67 : isGoalW target stalledParent_67.2.ws = false :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma refutedFrame_67 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_67.1 stalledParent_67.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_67 wrongOutput_67 childReplays_67

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_67 : batchCompute 11 (packetGroup_13.getD 2 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_13.getD 2 (false,0,0,0)) stalledParent_67 rfl rfl refutedFrame_67

end PEqualNP.Lease125030FastLower.SecondOmitOne
