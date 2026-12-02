import SecondOmitOneSplitData
import NestedReplayTools

namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower

def rejectChild_73 (c : Bool × St) : Bool :=
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (8+2) c.1 c.2

def fallback_73_14 : Bool × St := (false, ⟨0, 0, []⟩)
def subframe_73_14 := restart_73.getD 14 fallback_73_14
def submoves_73_14 := refinedMoves frozenInputs frozenBanks lanes 12 12 cell pairBits guard (7+2) subframe_73_14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_73_0 : ((restart_73.drop 0).take 1).all rejectChild_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_73_1 : ((restart_73.drop 1).take 1).all rejectChild_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_73_2 : ((restart_73.drop 2).take 1).all rejectChild_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_73_3 : ((restart_73.drop 3).take 1).all rejectChild_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_73_4 : ((restart_73.drop 4).take 1).all rejectChild_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_73_5 : ((restart_73.drop 5).take 1).all rejectChild_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_73_6 : ((restart_73.drop 6).take 1).all rejectChild_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_73_7 : ((restart_73.drop 7).take 1).all rejectChild_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_73_8 : ((restart_73.drop 8).take 1).all rejectChild_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_73_9 : ((restart_73.drop 9).take 1).all rejectChild_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_73_10 : ((restart_73.drop 10).take 1).all rejectChild_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_73_11 : ((restart_73.drop 11).take 1).all rejectChild_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_73_12 : ((restart_73.drop 12).take 1).all rejectChild_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_73_13 : ((restart_73.drop 13).take 1).all rejectChild_73 = true := by decide +kernel

def rejectDetail_73_14 (c : Bool × St) : Bool := !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (7+2) c.1 c.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bridge_73_14 :
    ((restart_73.drop 14).take 1) = [subframe_73_14] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_73_14_0 : ((submoves_73_14.drop 0).take 2).all rejectDetail_73_14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_73_14_2 : ((submoves_73_14.drop 2).take 2).all rejectDetail_73_14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_73_14_4 : ((submoves_73_14.drop 4).take 2).all rejectDetail_73_14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_73_14_6 : ((submoves_73_14.drop 6).take 2).all rejectDetail_73_14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_73_14_8 : ((submoves_73_14.drop 8).take 2).all rejectDetail_73_14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_73_14_10 : ((submoves_73_14.drop 10).take 2).all rejectDetail_73_14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_73_14_12 : ((submoves_73_14.drop 12).take 2).all rejectDetail_73_14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_73_14_14 : ((submoves_73_14.drop 14).take 2).all rejectDetail_73_14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_73_14_16 : ((submoves_73_14.drop 16).take 2).all rejectDetail_73_14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_73_14_18 : ((submoves_73_14.drop 18).take 2).all rejectDetail_73_14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_73_14_20 : ((submoves_73_14.drop 20).take 2).all rejectDetail_73_14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_73_14_22 : ((submoves_73_14.drop 22).take 2).all rejectDetail_73_14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma end_73_14 : (submoves_73_14.drop 24).all rejectDetail_73_14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma done_73_14 : submoves_73_14.all rejectDetail_73_14 = true :=
  all_next submoves_73_14 rejectDetail_73_14 0 2 d_73_14_0 (
  all_next submoves_73_14 rejectDetail_73_14 2 2 d_73_14_2 (
  all_next submoves_73_14 rejectDetail_73_14 4 2 d_73_14_4 (
  all_next submoves_73_14 rejectDetail_73_14 6 2 d_73_14_6 (
  all_next submoves_73_14 rejectDetail_73_14 8 2 d_73_14_8 (
  all_next submoves_73_14 rejectDetail_73_14 10 2 d_73_14_10 (
  all_next submoves_73_14 rejectDetail_73_14 12 2 d_73_14_12 (
  all_next submoves_73_14 rejectDetail_73_14 14 2 d_73_14_14 (
  all_next submoves_73_14 rejectDetail_73_14 16 2 d_73_14_16 (
  all_next submoves_73_14 rejectDetail_73_14 18 2 d_73_14_18 (
  all_next submoves_73_14 rejectDetail_73_14 20 2 d_73_14_20 (
  all_next submoves_73_14 rejectDetail_73_14 22 2 d_73_14_22 (
  end_73_14))))))))))))

lemma miss_73_14 : isGoalW target subframe_73_14.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finished_73_14 : !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard (7+3) subframe_73_14.1 subframe_73_14.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12
    cell target neg pairBits guard 7 subframe_73_14 miss_73_14 done_73_14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_73_14 : ((restart_73.drop 14).take 1).all rejectChild_73 = true :=
  listSingletonCertified _ _ _ bridge_73_14
    (resultAtBudget (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard) (7+3) (8+2) subframe_73_14 rfl finished_73_14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_73_15 : ((restart_73.drop 15).take 1).all rejectChild_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_73_16 : ((restart_73.drop 16).take 1).all rejectChild_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_73_17 : ((restart_73.drop 17).take 1).all rejectChild_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_73_18 : ((restart_73.drop 18).take 1).all rejectChild_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_73_19 : ((restart_73.drop 19).take 1).all rejectChild_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_73_20 : ((restart_73.drop 20).take 1).all rejectChild_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_73_21 : ((restart_73.drop 21).take 1).all rejectChild_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_73_22 : ((restart_73.drop 22).take 1).all rejectChild_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_73_23 : ((restart_73.drop 23).take 1).all rejectChild_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exhausted_73 : (restart_73.drop 24).all rejectChild_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma childReplays_73 : restart_73.all rejectChild_73 = true :=
  all_next restart_73 rejectChild_73 0 1 window_73_0 (
  all_next restart_73 rejectChild_73 1 1 window_73_1 (
  all_next restart_73 rejectChild_73 2 1 window_73_2 (
  all_next restart_73 rejectChild_73 3 1 window_73_3 (
  all_next restart_73 rejectChild_73 4 1 window_73_4 (
  all_next restart_73 rejectChild_73 5 1 window_73_5 (
  all_next restart_73 rejectChild_73 6 1 window_73_6 (
  all_next restart_73 rejectChild_73 7 1 window_73_7 (
  all_next restart_73 rejectChild_73 8 1 window_73_8 (
  all_next restart_73 rejectChild_73 9 1 window_73_9 (
  all_next restart_73 rejectChild_73 10 1 window_73_10 (
  all_next restart_73 rejectChild_73 11 1 window_73_11 (
  all_next restart_73 rejectChild_73 12 1 window_73_12 (
  all_next restart_73 rejectChild_73 13 1 window_73_13 (
  all_next restart_73 rejectChild_73 14 1 window_73_14 (
  all_next restart_73 rejectChild_73 15 1 window_73_15 (
  all_next restart_73 rejectChild_73 16 1 window_73_16 (
  all_next restart_73 rejectChild_73 17 1 window_73_17 (
  all_next restart_73 rejectChild_73 18 1 window_73_18 (
  all_next restart_73 rejectChild_73 19 1 window_73_19 (
  all_next restart_73 rejectChild_73 20 1 window_73_20 (
  all_next restart_73 rejectChild_73 21 1 window_73_21 (
  all_next restart_73 rejectChild_73 22 1 window_73_22 (
  all_next restart_73 rejectChild_73 23 1 window_73_23 (
  exhausted_73))))))))))))))))))))))))

lemma wrongOutput_73 : isGoalW target stalledParent_73.2.ws = false :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma refutedFrame_73 :
    !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard
      (8+3) stalledParent_73.1 stalledParent_73.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard 8
    stalledParent_73 wrongOutput_73 childReplays_73

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_73 : batchCompute 11 (packetGroup_14.getD 3 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_14.getD 3 (false,0,0,0)) stalledParent_73 rfl rfl refutedFrame_73

end PEqualNP.Lease125030FastLower.SecondOmitOne
