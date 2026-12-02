import FirstOmitOneSplitData
import NestedReplayTools

namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def rejectChild_83 (c : Bool × St) : Bool :=
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (8+2) c.1 c.2

def fallback_83_17 : Bool × St := (false, ⟨0, 0, []⟩)
def subframe_83_17 := restart_83.getD 17 fallback_83_17
def submoves_83_17 := refinedMoves frozenInputs frozenBanks lanes 15 10 cell pairBits guard (7+2) subframe_83_17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_0 : ((restart_83.drop 0).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_1 : ((restart_83.drop 1).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_2 : ((restart_83.drop 2).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_3 : ((restart_83.drop 3).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_4 : ((restart_83.drop 4).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_5 : ((restart_83.drop 5).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_6 : ((restart_83.drop 6).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_7 : ((restart_83.drop 7).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_8 : ((restart_83.drop 8).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_9 : ((restart_83.drop 9).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_10 : ((restart_83.drop 10).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_11 : ((restart_83.drop 11).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_12 : ((restart_83.drop 12).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_13 : ((restart_83.drop 13).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_14 : ((restart_83.drop 14).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_15 : ((restart_83.drop 15).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_16 : ((restart_83.drop 16).take 1).all rejectChild_83 = true := by decide +kernel

def rejectDetail_83_17 (c : Bool × St) : Bool := !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (7+2) c.1 c.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bridge_83_17 :
    ((restart_83.drop 17).take 1) = [subframe_83_17] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_83_17_0 : ((submoves_83_17.drop 0).take 2).all rejectDetail_83_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_83_17_2 : ((submoves_83_17.drop 2).take 2).all rejectDetail_83_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_83_17_4 : ((submoves_83_17.drop 4).take 2).all rejectDetail_83_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_83_17_6 : ((submoves_83_17.drop 6).take 2).all rejectDetail_83_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_83_17_8 : ((submoves_83_17.drop 8).take 2).all rejectDetail_83_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_83_17_10 : ((submoves_83_17.drop 10).take 2).all rejectDetail_83_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_83_17_12 : ((submoves_83_17.drop 12).take 2).all rejectDetail_83_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_83_17_14 : ((submoves_83_17.drop 14).take 2).all rejectDetail_83_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_83_17_16 : ((submoves_83_17.drop 16).take 2).all rejectDetail_83_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_83_17_18 : ((submoves_83_17.drop 18).take 2).all rejectDetail_83_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_83_17_20 : ((submoves_83_17.drop 20).take 2).all rejectDetail_83_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_83_17_22 : ((submoves_83_17.drop 22).take 2).all rejectDetail_83_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_83_17_24 : ((submoves_83_17.drop 24).take 2).all rejectDetail_83_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_83_17_26 : ((submoves_83_17.drop 26).take 2).all rejectDetail_83_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_83_17_28 : ((submoves_83_17.drop 28).take 2).all rejectDetail_83_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_83_17_30 : ((submoves_83_17.drop 30).take 2).all rejectDetail_83_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_83_17_32 : ((submoves_83_17.drop 32).take 2).all rejectDetail_83_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_83_17_34 : ((submoves_83_17.drop 34).take 2).all rejectDetail_83_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_83_17_36 : ((submoves_83_17.drop 36).take 2).all rejectDetail_83_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_83_17_38 : ((submoves_83_17.drop 38).take 2).all rejectDetail_83_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_83_17_40 : ((submoves_83_17.drop 40).take 2).all rejectDetail_83_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_83_17_42 : ((submoves_83_17.drop 42).take 2).all rejectDetail_83_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_83_17_44 : ((submoves_83_17.drop 44).take 2).all rejectDetail_83_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_83_17_46 : ((submoves_83_17.drop 46).take 2).all rejectDetail_83_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_83_17_48 : ((submoves_83_17.drop 48).take 2).all rejectDetail_83_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_83_17_50 : ((submoves_83_17.drop 50).take 2).all rejectDetail_83_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_83_17_52 : ((submoves_83_17.drop 52).take 2).all rejectDetail_83_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d_83_17_54 : ((submoves_83_17.drop 54).take 2).all rejectDetail_83_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma end_83_17 : (submoves_83_17.drop 56).all rejectDetail_83_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma done_83_17 : submoves_83_17.all rejectDetail_83_17 = true :=
  all_next submoves_83_17 rejectDetail_83_17 0 2 d_83_17_0 (
  all_next submoves_83_17 rejectDetail_83_17 2 2 d_83_17_2 (
  all_next submoves_83_17 rejectDetail_83_17 4 2 d_83_17_4 (
  all_next submoves_83_17 rejectDetail_83_17 6 2 d_83_17_6 (
  all_next submoves_83_17 rejectDetail_83_17 8 2 d_83_17_8 (
  all_next submoves_83_17 rejectDetail_83_17 10 2 d_83_17_10 (
  all_next submoves_83_17 rejectDetail_83_17 12 2 d_83_17_12 (
  all_next submoves_83_17 rejectDetail_83_17 14 2 d_83_17_14 (
  all_next submoves_83_17 rejectDetail_83_17 16 2 d_83_17_16 (
  all_next submoves_83_17 rejectDetail_83_17 18 2 d_83_17_18 (
  all_next submoves_83_17 rejectDetail_83_17 20 2 d_83_17_20 (
  all_next submoves_83_17 rejectDetail_83_17 22 2 d_83_17_22 (
  all_next submoves_83_17 rejectDetail_83_17 24 2 d_83_17_24 (
  all_next submoves_83_17 rejectDetail_83_17 26 2 d_83_17_26 (
  all_next submoves_83_17 rejectDetail_83_17 28 2 d_83_17_28 (
  all_next submoves_83_17 rejectDetail_83_17 30 2 d_83_17_30 (
  all_next submoves_83_17 rejectDetail_83_17 32 2 d_83_17_32 (
  all_next submoves_83_17 rejectDetail_83_17 34 2 d_83_17_34 (
  all_next submoves_83_17 rejectDetail_83_17 36 2 d_83_17_36 (
  all_next submoves_83_17 rejectDetail_83_17 38 2 d_83_17_38 (
  all_next submoves_83_17 rejectDetail_83_17 40 2 d_83_17_40 (
  all_next submoves_83_17 rejectDetail_83_17 42 2 d_83_17_42 (
  all_next submoves_83_17 rejectDetail_83_17 44 2 d_83_17_44 (
  all_next submoves_83_17 rejectDetail_83_17 46 2 d_83_17_46 (
  all_next submoves_83_17 rejectDetail_83_17 48 2 d_83_17_48 (
  all_next submoves_83_17 rejectDetail_83_17 50 2 d_83_17_50 (
  all_next submoves_83_17 rejectDetail_83_17 52 2 d_83_17_52 (
  all_next submoves_83_17 rejectDetail_83_17 54 2 d_83_17_54 (
  end_83_17))))))))))))))))))))))))))))

lemma miss_83_17 : isGoalW target subframe_83_17.2.ws = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finished_83_17 : !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard (7+3) subframe_83_17.1 subframe_83_17.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10
    cell target neg pairBits guard 7 subframe_83_17 miss_83_17 done_83_17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_17 : ((restart_83.drop 17).take 1).all rejectChild_83 = true :=
  listSingletonCertified _ _ _ bridge_83_17
    (resultAtBudget (runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard) (7+3) (8+2) subframe_83_17 rfl finished_83_17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_18 : ((restart_83.drop 18).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_19 : ((restart_83.drop 19).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_20 : ((restart_83.drop 20).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_21 : ((restart_83.drop 21).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_22 : ((restart_83.drop 22).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_23 : ((restart_83.drop 23).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_24 : ((restart_83.drop 24).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_25 : ((restart_83.drop 25).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_26 : ((restart_83.drop 26).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_27 : ((restart_83.drop 27).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_28 : ((restart_83.drop 28).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_29 : ((restart_83.drop 29).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_30 : ((restart_83.drop 30).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_31 : ((restart_83.drop 31).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_32 : ((restart_83.drop 32).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_33 : ((restart_83.drop 33).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_34 : ((restart_83.drop 34).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_35 : ((restart_83.drop 35).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_36 : ((restart_83.drop 36).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_37 : ((restart_83.drop 37).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_38 : ((restart_83.drop 38).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_39 : ((restart_83.drop 39).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_40 : ((restart_83.drop 40).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_41 : ((restart_83.drop 41).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_42 : ((restart_83.drop 42).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_43 : ((restart_83.drop 43).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_44 : ((restart_83.drop 44).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_45 : ((restart_83.drop 45).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_46 : ((restart_83.drop 46).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_47 : ((restart_83.drop 47).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_48 : ((restart_83.drop 48).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_49 : ((restart_83.drop 49).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_50 : ((restart_83.drop 50).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_51 : ((restart_83.drop 51).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_52 : ((restart_83.drop 52).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_53 : ((restart_83.drop 53).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_54 : ((restart_83.drop 54).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_55 : ((restart_83.drop 55).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_56 : ((restart_83.drop 56).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_57 : ((restart_83.drop 57).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_58 : ((restart_83.drop 58).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_59 : ((restart_83.drop 59).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_60 : ((restart_83.drop 60).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_61 : ((restart_83.drop 61).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_62 : ((restart_83.drop 62).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma window_83_63 : ((restart_83.drop 63).take 1).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exhausted_83 : (restart_83.drop 64).all rejectChild_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma childReplays_83 : restart_83.all rejectChild_83 = true :=
  all_next restart_83 rejectChild_83 0 1 window_83_0 (
  all_next restart_83 rejectChild_83 1 1 window_83_1 (
  all_next restart_83 rejectChild_83 2 1 window_83_2 (
  all_next restart_83 rejectChild_83 3 1 window_83_3 (
  all_next restart_83 rejectChild_83 4 1 window_83_4 (
  all_next restart_83 rejectChild_83 5 1 window_83_5 (
  all_next restart_83 rejectChild_83 6 1 window_83_6 (
  all_next restart_83 rejectChild_83 7 1 window_83_7 (
  all_next restart_83 rejectChild_83 8 1 window_83_8 (
  all_next restart_83 rejectChild_83 9 1 window_83_9 (
  all_next restart_83 rejectChild_83 10 1 window_83_10 (
  all_next restart_83 rejectChild_83 11 1 window_83_11 (
  all_next restart_83 rejectChild_83 12 1 window_83_12 (
  all_next restart_83 rejectChild_83 13 1 window_83_13 (
  all_next restart_83 rejectChild_83 14 1 window_83_14 (
  all_next restart_83 rejectChild_83 15 1 window_83_15 (
  all_next restart_83 rejectChild_83 16 1 window_83_16 (
  all_next restart_83 rejectChild_83 17 1 window_83_17 (
  all_next restart_83 rejectChild_83 18 1 window_83_18 (
  all_next restart_83 rejectChild_83 19 1 window_83_19 (
  all_next restart_83 rejectChild_83 20 1 window_83_20 (
  all_next restart_83 rejectChild_83 21 1 window_83_21 (
  all_next restart_83 rejectChild_83 22 1 window_83_22 (
  all_next restart_83 rejectChild_83 23 1 window_83_23 (
  all_next restart_83 rejectChild_83 24 1 window_83_24 (
  all_next restart_83 rejectChild_83 25 1 window_83_25 (
  all_next restart_83 rejectChild_83 26 1 window_83_26 (
  all_next restart_83 rejectChild_83 27 1 window_83_27 (
  all_next restart_83 rejectChild_83 28 1 window_83_28 (
  all_next restart_83 rejectChild_83 29 1 window_83_29 (
  all_next restart_83 rejectChild_83 30 1 window_83_30 (
  all_next restart_83 rejectChild_83 31 1 window_83_31 (
  all_next restart_83 rejectChild_83 32 1 window_83_32 (
  all_next restart_83 rejectChild_83 33 1 window_83_33 (
  all_next restart_83 rejectChild_83 34 1 window_83_34 (
  all_next restart_83 rejectChild_83 35 1 window_83_35 (
  all_next restart_83 rejectChild_83 36 1 window_83_36 (
  all_next restart_83 rejectChild_83 37 1 window_83_37 (
  all_next restart_83 rejectChild_83 38 1 window_83_38 (
  all_next restart_83 rejectChild_83 39 1 window_83_39 (
  all_next restart_83 rejectChild_83 40 1 window_83_40 (
  all_next restart_83 rejectChild_83 41 1 window_83_41 (
  all_next restart_83 rejectChild_83 42 1 window_83_42 (
  all_next restart_83 rejectChild_83 43 1 window_83_43 (
  all_next restart_83 rejectChild_83 44 1 window_83_44 (
  all_next restart_83 rejectChild_83 45 1 window_83_45 (
  all_next restart_83 rejectChild_83 46 1 window_83_46 (
  all_next restart_83 rejectChild_83 47 1 window_83_47 (
  all_next restart_83 rejectChild_83 48 1 window_83_48 (
  all_next restart_83 rejectChild_83 49 1 window_83_49 (
  all_next restart_83 rejectChild_83 50 1 window_83_50 (
  all_next restart_83 rejectChild_83 51 1 window_83_51 (
  all_next restart_83 rejectChild_83 52 1 window_83_52 (
  all_next restart_83 rejectChild_83 53 1 window_83_53 (
  all_next restart_83 rejectChild_83 54 1 window_83_54 (
  all_next restart_83 rejectChild_83 55 1 window_83_55 (
  all_next restart_83 rejectChild_83 56 1 window_83_56 (
  all_next restart_83 rejectChild_83 57 1 window_83_57 (
  all_next restart_83 rejectChild_83 58 1 window_83_58 (
  all_next restart_83 rejectChild_83 59 1 window_83_59 (
  all_next restart_83 rejectChild_83 60 1 window_83_60 (
  all_next restart_83 rejectChild_83 61 1 window_83_61 (
  all_next restart_83 rejectChild_83 62 1 window_83_62 (
  all_next restart_83 rejectChild_83 63 1 window_83_63 (
  exhausted_83))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

lemma wrongOutput_83 : isGoalW target stalledParent_83.2.ws = false :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma refutedFrame_83 :
    !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard
      (8+3) stalledParent_83.1 stalledParent_83.2 = true :=
  expandRefinedMoves frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 8
    stalledParent_83 wrongOutput_83 childReplays_83

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numerical_83 : batchCompute 11 (packetGroup_16.getD 3 (false,0,0,0)) = true :=
  compiledFromFrame batchCompute unpacked
    (runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard)
    (fun _ _ => rfl) 11 (8+3) (packetGroup_16.getD 3 (false,0,0,0)) stalledParent_83 rfl rfl refutedFrame_83

end PEqualNP.Lease125030FastLower.FirstOmitOne
