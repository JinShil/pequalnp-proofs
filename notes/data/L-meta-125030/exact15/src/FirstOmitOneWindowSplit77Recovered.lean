import FirstOmitOneSplitData
import NestedReplayTools

namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def rejectChild_77 (c : Bool × St) : Bool :=
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2

def fallback_77_16 : Bool × St := (false, ⟨0, 0, []⟩)
def subframe_77_16 := restart_77.getD 16 fallback_77_16
def submoves_77_16 := refinedMoves frozenInputs frozenBanks lanes 15 10 cell pairBits guard (7+2) subframe_77_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_0 : ((restart_77.drop 0).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_1 : ((restart_77.drop 1).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_2 : ((restart_77.drop 2).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_3 : ((restart_77.drop 3).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_4 : ((restart_77.drop 4).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_5 : ((restart_77.drop 5).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_6 : ((restart_77.drop 6).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_7 : ((restart_77.drop 7).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_8 : ((restart_77.drop 8).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_9 : ((restart_77.drop 9).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_10 : ((restart_77.drop 10).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_11 : ((restart_77.drop 11).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_12 : ((restart_77.drop 12).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_13 : ((restart_77.drop 13).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_14 : ((restart_77.drop 14).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_15 : ((restart_77.drop 15).take 1).all rejectChild_77 = true := by decide +kernel

def rejectDetail_77_16 (c : Bool × St) : Bool := !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (7+2) c.1 c.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bridge_77_16 :
    ((restart_77.drop 16).take 1) = [subframe_77_16] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_77_16_0 : ((submoves_77_16.drop 0).take 2).all rejectDetail_77_16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_77_16_2 : ((submoves_77_16.drop 2).take 2).all rejectDetail_77_16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_77_16_4 : ((submoves_77_16.drop 4).take 2).all rejectDetail_77_16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_77_16_6 : ((submoves_77_16.drop 6).take 2).all rejectDetail_77_16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_77_16_8 : ((submoves_77_16.drop 8).take 2).all rejectDetail_77_16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_77_16_10 : ((submoves_77_16.drop 10).take 2).all rejectDetail_77_16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_77_16_12 : ((submoves_77_16.drop 12).take 2).all rejectDetail_77_16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_77_16_14 : ((submoves_77_16.drop 14).take 2).all rejectDetail_77_16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_77_16_16 : ((submoves_77_16.drop 16).take 2).all rejectDetail_77_16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_77_16_18 : ((submoves_77_16.drop 18).take 2).all rejectDetail_77_16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_77_16_20 : ((submoves_77_16.drop 20).take 2).all rejectDetail_77_16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_77_16_22 : ((submoves_77_16.drop 22).take 2).all rejectDetail_77_16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma end_77_16 : (submoves_77_16.drop 24).all rejectDetail_77_16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma done_77_16 : submoves_77_16.all rejectDetail_77_16 = true :=
  all_next submoves_77_16 rejectDetail_77_16 0 2 d_77_16_0 (
  all_next submoves_77_16 rejectDetail_77_16 2 2 d_77_16_2 (
  all_next submoves_77_16 rejectDetail_77_16 4 2 d_77_16_4 (
  all_next submoves_77_16 rejectDetail_77_16 6 2 d_77_16_6 (
  all_next submoves_77_16 rejectDetail_77_16 8 2 d_77_16_8 (
  all_next submoves_77_16 rejectDetail_77_16 10 2 d_77_16_10 (
  all_next submoves_77_16 rejectDetail_77_16 12 2 d_77_16_12 (
  all_next submoves_77_16 rejectDetail_77_16 14 2 d_77_16_14 (
  all_next submoves_77_16 rejectDetail_77_16 16 2 d_77_16_16 (
  all_next submoves_77_16 rejectDetail_77_16 18 2 d_77_16_18 (
  all_next submoves_77_16 rejectDetail_77_16 20 2 d_77_16_20 (
  all_next submoves_77_16 rejectDetail_77_16 22 2 d_77_16_22 (
  end_77_16))))))))))))

lemma miss_77_16 : isGoalW target subframe_77_16.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finished_77_16 : !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (7+3) subframe_77_16.1 subframe_77_16.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10
    cell target neg pairBits guard 7 subframe_77_16 miss_77_16 done_77_16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_16 : ((restart_77.drop 16).take 1).all rejectChild_77 = true :=
  listSingletonCertified _ _ _ bridge_77_16
    (resultAtBudget (runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard) (7+3) (8+2) subframe_77_16 rfl finished_77_16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_17 : ((restart_77.drop 17).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_18 : ((restart_77.drop 18).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_19 : ((restart_77.drop 19).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_20 : ((restart_77.drop 20).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_21 : ((restart_77.drop 21).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_22 : ((restart_77.drop 22).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_23 : ((restart_77.drop 23).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_24 : ((restart_77.drop 24).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_25 : ((restart_77.drop 25).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_26 : ((restart_77.drop 26).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_27 : ((restart_77.drop 27).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_28 : ((restart_77.drop 28).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_29 : ((restart_77.drop 29).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_30 : ((restart_77.drop 30).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_31 : ((restart_77.drop 31).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_32 : ((restart_77.drop 32).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_33 : ((restart_77.drop 33).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_34 : ((restart_77.drop 34).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_35 : ((restart_77.drop 35).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_36 : ((restart_77.drop 36).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_37 : ((restart_77.drop 37).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_38 : ((restart_77.drop 38).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_39 : ((restart_77.drop 39).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_40 : ((restart_77.drop 40).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_41 : ((restart_77.drop 41).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_42 : ((restart_77.drop 42).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_43 : ((restart_77.drop 43).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_77_44 : ((restart_77.drop 44).take 1).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exhausted_77 : (restart_77.drop 45).all rejectChild_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma childReplays_77 : restart_77.all rejectChild_77 = true :=
  all_next restart_77 rejectChild_77 0 1 window_77_0 (
  all_next restart_77 rejectChild_77 1 1 window_77_1 (
  all_next restart_77 rejectChild_77 2 1 window_77_2 (
  all_next restart_77 rejectChild_77 3 1 window_77_3 (
  all_next restart_77 rejectChild_77 4 1 window_77_4 (
  all_next restart_77 rejectChild_77 5 1 window_77_5 (
  all_next restart_77 rejectChild_77 6 1 window_77_6 (
  all_next restart_77 rejectChild_77 7 1 window_77_7 (
  all_next restart_77 rejectChild_77 8 1 window_77_8 (
  all_next restart_77 rejectChild_77 9 1 window_77_9 (
  all_next restart_77 rejectChild_77 10 1 window_77_10 (
  all_next restart_77 rejectChild_77 11 1 window_77_11 (
  all_next restart_77 rejectChild_77 12 1 window_77_12 (
  all_next restart_77 rejectChild_77 13 1 window_77_13 (
  all_next restart_77 rejectChild_77 14 1 window_77_14 (
  all_next restart_77 rejectChild_77 15 1 window_77_15 (
  all_next restart_77 rejectChild_77 16 1 window_77_16 (
  all_next restart_77 rejectChild_77 17 1 window_77_17 (
  all_next restart_77 rejectChild_77 18 1 window_77_18 (
  all_next restart_77 rejectChild_77 19 1 window_77_19 (
  all_next restart_77 rejectChild_77 20 1 window_77_20 (
  all_next restart_77 rejectChild_77 21 1 window_77_21 (
  all_next restart_77 rejectChild_77 22 1 window_77_22 (
  all_next restart_77 rejectChild_77 23 1 window_77_23 (
  all_next restart_77 rejectChild_77 24 1 window_77_24 (
  all_next restart_77 rejectChild_77 25 1 window_77_25 (
  all_next restart_77 rejectChild_77 26 1 window_77_26 (
  all_next restart_77 rejectChild_77 27 1 window_77_27 (
  all_next restart_77 rejectChild_77 28 1 window_77_28 (
  all_next restart_77 rejectChild_77 29 1 window_77_29 (
  all_next restart_77 rejectChild_77 30 1 window_77_30 (
  all_next restart_77 rejectChild_77 31 1 window_77_31 (
  all_next restart_77 rejectChild_77 32 1 window_77_32 (
  all_next restart_77 rejectChild_77 33 1 window_77_33 (
  all_next restart_77 rejectChild_77 34 1 window_77_34 (
  all_next restart_77 rejectChild_77 35 1 window_77_35 (
  all_next restart_77 rejectChild_77 36 1 window_77_36 (
  all_next restart_77 rejectChild_77 37 1 window_77_37 (
  all_next restart_77 rejectChild_77 38 1 window_77_38 (
  all_next restart_77 rejectChild_77 39 1 window_77_39 (
  all_next restart_77 rejectChild_77 40 1 window_77_40 (
  all_next restart_77 rejectChild_77 41 1 window_77_41 (
  all_next restart_77 rejectChild_77 42 1 window_77_42 (
  all_next restart_77 rejectChild_77 43 1 window_77_43 (
  all_next restart_77 rejectChild_77 44 1 window_77_44 (
  exhausted_77)))))))))))))))))))))))))))))))))))))))))))))

lemma wrongOutput_77 : isGoalW target stalledParent_77.2.ws = false :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma refutedFrame_77 :
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard
      (8+3) stalledParent_77.1 stalledParent_77.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8
    stalledParent_77 wrongOutput_77 childReplays_77

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_77 : batchCompute 11 (packetGroup_15.getD 2 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_15.getD 2 (false,0,0,0)) stalledParent_77 rfl rfl refutedFrame_77

end PEqualNP.Lease125030FastLower.FirstOmitOne
