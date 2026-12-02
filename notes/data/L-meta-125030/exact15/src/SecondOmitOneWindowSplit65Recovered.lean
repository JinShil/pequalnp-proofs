import SecondOmitOneSplitData
import NestedReplayTools

namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def rejectChild_65 (c : Bool × St) : Bool :=
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2

def fallback_65_6 : Bool × St := (false, ⟨0, 0, []⟩)
def subframe_65_6 := restart_65.getD 6 fallback_65_6
def submoves_65_6 := refinedMoves frozenInputs frozenBanks lanes 12 12 cell pairBits guard (7+2) subframe_65_6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_65_0 : ((restart_65.drop 0).take 1).all rejectChild_65 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_65_1 : ((restart_65.drop 1).take 1).all rejectChild_65 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_65_2 : ((restart_65.drop 2).take 1).all rejectChild_65 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_65_3 : ((restart_65.drop 3).take 1).all rejectChild_65 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_65_4 : ((restart_65.drop 4).take 1).all rejectChild_65 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_65_5 : ((restart_65.drop 5).take 1).all rejectChild_65 = true := by decide +kernel

def rejectDetail_65_6 (c : Bool × St) : Bool := !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (7+2) c.1 c.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bridge_65_6 :
    ((restart_65.drop 6).take 1) = [subframe_65_6] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_65_6_0 : ((submoves_65_6.drop 0).take 2).all rejectDetail_65_6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_65_6_2 : ((submoves_65_6.drop 2).take 2).all rejectDetail_65_6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_65_6_4 : ((submoves_65_6.drop 4).take 2).all rejectDetail_65_6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_65_6_6 : ((submoves_65_6.drop 6).take 2).all rejectDetail_65_6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_65_6_8 : ((submoves_65_6.drop 8).take 2).all rejectDetail_65_6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_65_6_10 : ((submoves_65_6.drop 10).take 2).all rejectDetail_65_6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_65_6_12 : ((submoves_65_6.drop 12).take 2).all rejectDetail_65_6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_65_6_14 : ((submoves_65_6.drop 14).take 2).all rejectDetail_65_6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_65_6_16 : ((submoves_65_6.drop 16).take 2).all rejectDetail_65_6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_65_6_18 : ((submoves_65_6.drop 18).take 2).all rejectDetail_65_6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma end_65_6 : (submoves_65_6.drop 20).all rejectDetail_65_6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma done_65_6 : submoves_65_6.all rejectDetail_65_6 = true :=
  all_next submoves_65_6 rejectDetail_65_6 0 2 d_65_6_0 (
  all_next submoves_65_6 rejectDetail_65_6 2 2 d_65_6_2 (
  all_next submoves_65_6 rejectDetail_65_6 4 2 d_65_6_4 (
  all_next submoves_65_6 rejectDetail_65_6 6 2 d_65_6_6 (
  all_next submoves_65_6 rejectDetail_65_6 8 2 d_65_6_8 (
  all_next submoves_65_6 rejectDetail_65_6 10 2 d_65_6_10 (
  all_next submoves_65_6 rejectDetail_65_6 12 2 d_65_6_12 (
  all_next submoves_65_6 rejectDetail_65_6 14 2 d_65_6_14 (
  all_next submoves_65_6 rejectDetail_65_6 16 2 d_65_6_16 (
  all_next submoves_65_6 rejectDetail_65_6 18 2 d_65_6_18 (
  end_65_6))))))))))

lemma miss_65_6 : isGoalW target subframe_65_6.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finished_65_6 : !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (7+3) subframe_65_6.1 subframe_65_6.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12
    cell target neg pairBits guard 7 subframe_65_6 miss_65_6 done_65_6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_65_6 : ((restart_65.drop 6).take 1).all rejectChild_65 = true :=
  listSingletonCertified _ _ _ bridge_65_6
    (resultAtBudget (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard) (7+3) (8+2) subframe_65_6 rfl finished_65_6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_65_7 : ((restart_65.drop 7).take 1).all rejectChild_65 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_65_8 : ((restart_65.drop 8).take 1).all rejectChild_65 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_65_9 : ((restart_65.drop 9).take 1).all rejectChild_65 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_65_10 : ((restart_65.drop 10).take 1).all rejectChild_65 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_65_11 : ((restart_65.drop 11).take 1).all rejectChild_65 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_65_12 : ((restart_65.drop 12).take 1).all rejectChild_65 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_65_13 : ((restart_65.drop 13).take 1).all rejectChild_65 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_65_14 : ((restart_65.drop 14).take 1).all rejectChild_65 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_65_15 : ((restart_65.drop 15).take 1).all rejectChild_65 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_65_16 : ((restart_65.drop 16).take 1).all rejectChild_65 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_65_17 : ((restart_65.drop 17).take 1).all rejectChild_65 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_65_18 : ((restart_65.drop 18).take 1).all rejectChild_65 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_65_19 : ((restart_65.drop 19).take 1).all rejectChild_65 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_65_20 : ((restart_65.drop 20).take 1).all rejectChild_65 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_65_21 : ((restart_65.drop 21).take 1).all rejectChild_65 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_65_22 : ((restart_65.drop 22).take 1).all rejectChild_65 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_65_23 : ((restart_65.drop 23).take 1).all rejectChild_65 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exhausted_65 : (restart_65.drop 24).all rejectChild_65 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma childReplays_65 : restart_65.all rejectChild_65 = true :=
  all_next restart_65 rejectChild_65 0 1 window_65_0 (
  all_next restart_65 rejectChild_65 1 1 window_65_1 (
  all_next restart_65 rejectChild_65 2 1 window_65_2 (
  all_next restart_65 rejectChild_65 3 1 window_65_3 (
  all_next restart_65 rejectChild_65 4 1 window_65_4 (
  all_next restart_65 rejectChild_65 5 1 window_65_5 (
  all_next restart_65 rejectChild_65 6 1 window_65_6 (
  all_next restart_65 rejectChild_65 7 1 window_65_7 (
  all_next restart_65 rejectChild_65 8 1 window_65_8 (
  all_next restart_65 rejectChild_65 9 1 window_65_9 (
  all_next restart_65 rejectChild_65 10 1 window_65_10 (
  all_next restart_65 rejectChild_65 11 1 window_65_11 (
  all_next restart_65 rejectChild_65 12 1 window_65_12 (
  all_next restart_65 rejectChild_65 13 1 window_65_13 (
  all_next restart_65 rejectChild_65 14 1 window_65_14 (
  all_next restart_65 rejectChild_65 15 1 window_65_15 (
  all_next restart_65 rejectChild_65 16 1 window_65_16 (
  all_next restart_65 rejectChild_65 17 1 window_65_17 (
  all_next restart_65 rejectChild_65 18 1 window_65_18 (
  all_next restart_65 rejectChild_65 19 1 window_65_19 (
  all_next restart_65 rejectChild_65 20 1 window_65_20 (
  all_next restart_65 rejectChild_65 21 1 window_65_21 (
  all_next restart_65 rejectChild_65 22 1 window_65_22 (
  all_next restart_65 rejectChild_65 23 1 window_65_23 (
  exhausted_65))))))))))))))))))))))))

lemma wrongOutput_65 : isGoalW target stalledParent_65.2.ws = false :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma refutedFrame_65 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_65.1 stalledParent_65.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_65 wrongOutput_65 childReplays_65

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_65 : batchCompute 11 (packetGroup_13.getD 0 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_13.getD 0 (false,0,0,0)) stalledParent_65 rfl rfl refutedFrame_65

end PEqualNP.Lease125030FastLower.SecondOmitOne
