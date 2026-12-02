import FirstOmitOneSplitData
import NestedReplayTools

namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def rejectChild_78 (c : Bool × St) : Bool :=
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2

def fallback_78_15 : Bool × St := (false, ⟨0, 0, []⟩)
def subframe_78_15 := restart_78.getD 15 fallback_78_15
def submoves_78_15 := refinedMoves frozenInputs frozenBanks lanes 15 10 cell pairBits guard (7+2) subframe_78_15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_0 : ((restart_78.drop 0).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_1 : ((restart_78.drop 1).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_2 : ((restart_78.drop 2).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_3 : ((restart_78.drop 3).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_4 : ((restart_78.drop 4).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_5 : ((restart_78.drop 5).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_6 : ((restart_78.drop 6).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_7 : ((restart_78.drop 7).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_8 : ((restart_78.drop 8).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_9 : ((restart_78.drop 9).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_10 : ((restart_78.drop 10).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_11 : ((restart_78.drop 11).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_12 : ((restart_78.drop 12).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_13 : ((restart_78.drop 13).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_14 : ((restart_78.drop 14).take 1).all rejectChild_78 = true := by decide +kernel

def rejectDetail_78_15 (c : Bool × St) : Bool := !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (7+2) c.1 c.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bridge_78_15 :
    ((restart_78.drop 15).take 1) = [subframe_78_15] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_78_15_0 : ((submoves_78_15.drop 0).take 2).all rejectDetail_78_15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_78_15_2 : ((submoves_78_15.drop 2).take 2).all rejectDetail_78_15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_78_15_4 : ((submoves_78_15.drop 4).take 2).all rejectDetail_78_15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_78_15_6 : ((submoves_78_15.drop 6).take 2).all rejectDetail_78_15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_78_15_8 : ((submoves_78_15.drop 8).take 2).all rejectDetail_78_15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_78_15_10 : ((submoves_78_15.drop 10).take 2).all rejectDetail_78_15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_78_15_12 : ((submoves_78_15.drop 12).take 2).all rejectDetail_78_15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_78_15_14 : ((submoves_78_15.drop 14).take 2).all rejectDetail_78_15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_78_15_16 : ((submoves_78_15.drop 16).take 2).all rejectDetail_78_15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_78_15_18 : ((submoves_78_15.drop 18).take 2).all rejectDetail_78_15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_78_15_20 : ((submoves_78_15.drop 20).take 2).all rejectDetail_78_15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_78_15_22 : ((submoves_78_15.drop 22).take 2).all rejectDetail_78_15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_78_15_24 : ((submoves_78_15.drop 24).take 2).all rejectDetail_78_15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_78_15_26 : ((submoves_78_15.drop 26).take 2).all rejectDetail_78_15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_78_15_28 : ((submoves_78_15.drop 28).take 2).all rejectDetail_78_15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_78_15_30 : ((submoves_78_15.drop 30).take 2).all rejectDetail_78_15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_78_15_32 : ((submoves_78_15.drop 32).take 2).all rejectDetail_78_15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_78_15_34 : ((submoves_78_15.drop 34).take 2).all rejectDetail_78_15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_78_15_36 : ((submoves_78_15.drop 36).take 2).all rejectDetail_78_15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_78_15_38 : ((submoves_78_15.drop 38).take 2).all rejectDetail_78_15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_78_15_40 : ((submoves_78_15.drop 40).take 2).all rejectDetail_78_15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_78_15_42 : ((submoves_78_15.drop 42).take 2).all rejectDetail_78_15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_78_15_44 : ((submoves_78_15.drop 44).take 2).all rejectDetail_78_15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_78_15_46 : ((submoves_78_15.drop 46).take 2).all rejectDetail_78_15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_78_15_48 : ((submoves_78_15.drop 48).take 2).all rejectDetail_78_15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_78_15_50 : ((submoves_78_15.drop 50).take 2).all rejectDetail_78_15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma end_78_15 : (submoves_78_15.drop 52).all rejectDetail_78_15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma done_78_15 : submoves_78_15.all rejectDetail_78_15 = true :=
  all_next submoves_78_15 rejectDetail_78_15 0 2 d_78_15_0 (
  all_next submoves_78_15 rejectDetail_78_15 2 2 d_78_15_2 (
  all_next submoves_78_15 rejectDetail_78_15 4 2 d_78_15_4 (
  all_next submoves_78_15 rejectDetail_78_15 6 2 d_78_15_6 (
  all_next submoves_78_15 rejectDetail_78_15 8 2 d_78_15_8 (
  all_next submoves_78_15 rejectDetail_78_15 10 2 d_78_15_10 (
  all_next submoves_78_15 rejectDetail_78_15 12 2 d_78_15_12 (
  all_next submoves_78_15 rejectDetail_78_15 14 2 d_78_15_14 (
  all_next submoves_78_15 rejectDetail_78_15 16 2 d_78_15_16 (
  all_next submoves_78_15 rejectDetail_78_15 18 2 d_78_15_18 (
  all_next submoves_78_15 rejectDetail_78_15 20 2 d_78_15_20 (
  all_next submoves_78_15 rejectDetail_78_15 22 2 d_78_15_22 (
  all_next submoves_78_15 rejectDetail_78_15 24 2 d_78_15_24 (
  all_next submoves_78_15 rejectDetail_78_15 26 2 d_78_15_26 (
  all_next submoves_78_15 rejectDetail_78_15 28 2 d_78_15_28 (
  all_next submoves_78_15 rejectDetail_78_15 30 2 d_78_15_30 (
  all_next submoves_78_15 rejectDetail_78_15 32 2 d_78_15_32 (
  all_next submoves_78_15 rejectDetail_78_15 34 2 d_78_15_34 (
  all_next submoves_78_15 rejectDetail_78_15 36 2 d_78_15_36 (
  all_next submoves_78_15 rejectDetail_78_15 38 2 d_78_15_38 (
  all_next submoves_78_15 rejectDetail_78_15 40 2 d_78_15_40 (
  all_next submoves_78_15 rejectDetail_78_15 42 2 d_78_15_42 (
  all_next submoves_78_15 rejectDetail_78_15 44 2 d_78_15_44 (
  all_next submoves_78_15 rejectDetail_78_15 46 2 d_78_15_46 (
  all_next submoves_78_15 rejectDetail_78_15 48 2 d_78_15_48 (
  all_next submoves_78_15 rejectDetail_78_15 50 2 d_78_15_50 (
  end_78_15))))))))))))))))))))))))))

lemma miss_78_15 : isGoalW target subframe_78_15.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finished_78_15 : !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (7+3) subframe_78_15.1 subframe_78_15.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10
    cell target neg pairBits guard 7 subframe_78_15 miss_78_15 done_78_15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_15 : ((restart_78.drop 15).take 1).all rejectChild_78 = true :=
  listSingletonCertified _ _ _ bridge_78_15
    (resultAtBudget (runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard) (7+3) (8+2) subframe_78_15 rfl finished_78_15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_16 : ((restart_78.drop 16).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_17 : ((restart_78.drop 17).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_18 : ((restart_78.drop 18).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_19 : ((restart_78.drop 19).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_20 : ((restart_78.drop 20).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_21 : ((restart_78.drop 21).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_22 : ((restart_78.drop 22).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_23 : ((restart_78.drop 23).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_24 : ((restart_78.drop 24).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_25 : ((restart_78.drop 25).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_26 : ((restart_78.drop 26).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_27 : ((restart_78.drop 27).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_28 : ((restart_78.drop 28).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_29 : ((restart_78.drop 29).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_30 : ((restart_78.drop 30).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_31 : ((restart_78.drop 31).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_32 : ((restart_78.drop 32).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_33 : ((restart_78.drop 33).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_34 : ((restart_78.drop 34).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_35 : ((restart_78.drop 35).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_36 : ((restart_78.drop 36).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_37 : ((restart_78.drop 37).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_38 : ((restart_78.drop 38).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_39 : ((restart_78.drop 39).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_40 : ((restart_78.drop 40).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_41 : ((restart_78.drop 41).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_42 : ((restart_78.drop 42).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_43 : ((restart_78.drop 43).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_44 : ((restart_78.drop 44).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_45 : ((restart_78.drop 45).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_46 : ((restart_78.drop 46).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_47 : ((restart_78.drop 47).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_48 : ((restart_78.drop 48).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_49 : ((restart_78.drop 49).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_50 : ((restart_78.drop 50).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_51 : ((restart_78.drop 51).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_52 : ((restart_78.drop 52).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_53 : ((restart_78.drop 53).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_54 : ((restart_78.drop 54).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_55 : ((restart_78.drop 55).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_56 : ((restart_78.drop 56).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_78_57 : ((restart_78.drop 57).take 1).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exhausted_78 : (restart_78.drop 58).all rejectChild_78 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma childReplays_78 : restart_78.all rejectChild_78 = true :=
  all_next restart_78 rejectChild_78 0 1 window_78_0 (
  all_next restart_78 rejectChild_78 1 1 window_78_1 (
  all_next restart_78 rejectChild_78 2 1 window_78_2 (
  all_next restart_78 rejectChild_78 3 1 window_78_3 (
  all_next restart_78 rejectChild_78 4 1 window_78_4 (
  all_next restart_78 rejectChild_78 5 1 window_78_5 (
  all_next restart_78 rejectChild_78 6 1 window_78_6 (
  all_next restart_78 rejectChild_78 7 1 window_78_7 (
  all_next restart_78 rejectChild_78 8 1 window_78_8 (
  all_next restart_78 rejectChild_78 9 1 window_78_9 (
  all_next restart_78 rejectChild_78 10 1 window_78_10 (
  all_next restart_78 rejectChild_78 11 1 window_78_11 (
  all_next restart_78 rejectChild_78 12 1 window_78_12 (
  all_next restart_78 rejectChild_78 13 1 window_78_13 (
  all_next restart_78 rejectChild_78 14 1 window_78_14 (
  all_next restart_78 rejectChild_78 15 1 window_78_15 (
  all_next restart_78 rejectChild_78 16 1 window_78_16 (
  all_next restart_78 rejectChild_78 17 1 window_78_17 (
  all_next restart_78 rejectChild_78 18 1 window_78_18 (
  all_next restart_78 rejectChild_78 19 1 window_78_19 (
  all_next restart_78 rejectChild_78 20 1 window_78_20 (
  all_next restart_78 rejectChild_78 21 1 window_78_21 (
  all_next restart_78 rejectChild_78 22 1 window_78_22 (
  all_next restart_78 rejectChild_78 23 1 window_78_23 (
  all_next restart_78 rejectChild_78 24 1 window_78_24 (
  all_next restart_78 rejectChild_78 25 1 window_78_25 (
  all_next restart_78 rejectChild_78 26 1 window_78_26 (
  all_next restart_78 rejectChild_78 27 1 window_78_27 (
  all_next restart_78 rejectChild_78 28 1 window_78_28 (
  all_next restart_78 rejectChild_78 29 1 window_78_29 (
  all_next restart_78 rejectChild_78 30 1 window_78_30 (
  all_next restart_78 rejectChild_78 31 1 window_78_31 (
  all_next restart_78 rejectChild_78 32 1 window_78_32 (
  all_next restart_78 rejectChild_78 33 1 window_78_33 (
  all_next restart_78 rejectChild_78 34 1 window_78_34 (
  all_next restart_78 rejectChild_78 35 1 window_78_35 (
  all_next restart_78 rejectChild_78 36 1 window_78_36 (
  all_next restart_78 rejectChild_78 37 1 window_78_37 (
  all_next restart_78 rejectChild_78 38 1 window_78_38 (
  all_next restart_78 rejectChild_78 39 1 window_78_39 (
  all_next restart_78 rejectChild_78 40 1 window_78_40 (
  all_next restart_78 rejectChild_78 41 1 window_78_41 (
  all_next restart_78 rejectChild_78 42 1 window_78_42 (
  all_next restart_78 rejectChild_78 43 1 window_78_43 (
  all_next restart_78 rejectChild_78 44 1 window_78_44 (
  all_next restart_78 rejectChild_78 45 1 window_78_45 (
  all_next restart_78 rejectChild_78 46 1 window_78_46 (
  all_next restart_78 rejectChild_78 47 1 window_78_47 (
  all_next restart_78 rejectChild_78 48 1 window_78_48 (
  all_next restart_78 rejectChild_78 49 1 window_78_49 (
  all_next restart_78 rejectChild_78 50 1 window_78_50 (
  all_next restart_78 rejectChild_78 51 1 window_78_51 (
  all_next restart_78 rejectChild_78 52 1 window_78_52 (
  all_next restart_78 rejectChild_78 53 1 window_78_53 (
  all_next restart_78 rejectChild_78 54 1 window_78_54 (
  all_next restart_78 rejectChild_78 55 1 window_78_55 (
  all_next restart_78 rejectChild_78 56 1 window_78_56 (
  all_next restart_78 rejectChild_78 57 1 window_78_57 (
  exhausted_78))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

lemma wrongOutput_78 : isGoalW target stalledParent_78.2.ws = false :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma refutedFrame_78 :
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard
      (8+3) stalledParent_78.1 stalledParent_78.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8
    stalledParent_78 wrongOutput_78 childReplays_78

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_78 : batchCompute 11 (packetGroup_15.getD 3 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_15.getD 3 (false,0,0,0)) stalledParent_78 rfl rfl refutedFrame_78

end PEqualNP.Lease125030FastLower.FirstOmitOne
