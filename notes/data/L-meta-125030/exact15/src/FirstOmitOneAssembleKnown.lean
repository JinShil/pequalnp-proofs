import FirstOmitOneIndivid50To60
import FirstOmitOnePackedData
import FirstOmitOnePartialDirect0
import FirstOmitOnePartialDirect1
import FirstOmitOnePartialDirect2
import FirstOmitOneSplitReplay0
import FirstOmitOneSplitReplay1
import FirstOmitOneSplitReplay10
import FirstOmitOneSplitReplay11
import FirstOmitOneSplitReplay12
import FirstOmitOneSplitReplay13
import FirstOmitOneSplitReplay14
import FirstOmitOneSplitReplay15
import FirstOmitOneSplitReplay16
import FirstOmitOneSplitReplay17
import FirstOmitOneSplitReplay18
import FirstOmitOneSplitReplay19
import FirstOmitOneSplitReplay20
import FirstOmitOneSplitReplay21
import FirstOmitOneSplitReplay22
import FirstOmitOneSplitReplay23
import FirstOmitOneSplitReplay24
import FirstOmitOneSplitReplay25
import FirstOmitOneSplitReplay26
import FirstOmitOneSplitReplay27
import FirstOmitOneSplitReplay28
import FirstOmitOneSplitReplay29
import FirstOmitOneSplitReplay2Assemble
import FirstOmitOneSplitReplay3
import FirstOmitOneSplitReplay33
import FirstOmitOneSplitReplay37
import FirstOmitOneSplitReplay4
import FirstOmitOneSplitReplay43
import FirstOmitOneSplitReplay5
import FirstOmitOneSplitReplay6
import FirstOmitOneSplitReplay60
import FirstOmitOneSplitReplay61
import FirstOmitOneSplitReplay62
import FirstOmitOneSplitReplay63
import FirstOmitOneSplitReplay64
import FirstOmitOneSplitReplay65
import FirstOmitOneSplitReplay66
import FirstOmitOneSplitReplay67
import FirstOmitOneSplitReplay68
import FirstOmitOneSplitReplay69
import FirstOmitOneSplitReplay7
import FirstOmitOneSplitReplay70
import FirstOmitOneSplitReplay71
import FirstOmitOneSplitReplay72
import FirstOmitOneSplitReplay73
import FirstOmitOneSplitReplay74
import FirstOmitOneSplitReplay75
import FirstOmitOneSplitReplay76
import FirstOmitOneSplitReplay79
import FirstOmitOneSplitReplay8
import FirstOmitOneSplitReplay9
import FirstOmitOneWindowSplit77Recovered
import FirstOmitOneWindowSplit78Recovered
import FirstOmitOneWindowSplit82Assembly
import FirstOmitOneWindowSplit83Recovered

namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

lemma checkedPositions (items : List GatePacket) (test : GatePacket → Bool)
    (opts : ∀ j < items.length, test (items.getD j (false,0,0,0)) = true) :
    items.all test = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨j, hj, same⟩ := List.mem_iff_getElem.mp hx
  have check := opts j hj
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some] at check
  exact same ▸ check

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem completePacked
    : roots.all refinedResult = true := by
  apply assemble
  have parts_0 : packetGroup_0.all (batchCompute 11) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_0
      · exact numerical_1
      · exact numerical_2
      · exact numerical_3
      · exact numerical_4
    )
  have parts_1 : packetGroup_1.all (batchCompute 11) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_5
      · exact numerical_6
      · exact numerical_7
      · exact numerical_8
      · exact numerical_9
    )
  have parts_2 : packetGroup_2.all (batchCompute 11) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_10
      · exact numerical_11
      · exact numerical_12
      · exact numerical_13
      · exact numerical_14
    )
  have parts_3 : packetGroup_3.all (batchCompute 11) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_15
      · exact numerical_16
      · exact numerical_17
      · exact numerical_18
      · exact numerical_19
    )
  have parts_4 : packetGroup_4.all (batchCompute 11) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_20
      · exact numerical_21
      · exact numerical_22
      · exact numerical_23
      · exact numerical_24
    )
  have parts_5 : packetGroup_5.all (batchCompute 11) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_25
      · exact numerical_26
      · exact numerical_27
      · exact numerical_28
      · exact numerical_29
    )
  have parts_6 : packetGroup_6.all (batchCompute 11) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_30
      · exact numerical_31
      · exact numerical_32
      · exact numerical_33
      · exact numerical_34
    )
  have parts_7 : packetGroup_7.all (batchCompute 11) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_35
      · exact numerical_36
      · exact numerical_37
      · exact numerical_38
      · exact numerical_39
    )
  have parts_8 : packetGroup_8.all (batchCompute 11) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_40
      · exact numerical_41
      · exact numerical_42
      · exact numerical_43
      · exact numerical_44
    )
  have parts_9 : packetGroup_9.all (batchCompute 11) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_45
      · exact numerical_46
      · exact numerical_47
      · exact numerical_48
      · exact numerical_49
    )
  have parts_10 : packetGroup_10.all (batchCompute 11) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_50
      · exact numerical_51
      · exact numerical_52
      · exact numerical_53
      · exact numerical_54
    )
  have parts_11 : packetGroup_11.all (batchCompute 11) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_55
      · exact numerical_56
      · exact numerical_57
      · exact numerical_58
      · exact numerical_59
    )
  have parts_12 : packetGroup_12.all (batchCompute 11) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_60
      · exact numerical_61
      · exact numerical_62
      · exact numerical_63
      · exact numerical_64
    )
  have parts_13 : packetGroup_13.all (batchCompute 11) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_65
      · exact numerical_66
      · exact numerical_67
      · exact numerical_68
      · exact numerical_69
    )
  have parts_14 : packetGroup_14.all (batchCompute 11) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_70
      · exact numerical_71
      · exact numerical_72
      · exact numerical_73
      · exact numerical_74
    )
  have parts_15 : packetGroup_15.all (batchCompute 11) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_75
      · exact numerical_76
      · exact numerical_77
      · exact numerical_78
      · exact numerical_79
    )
  have parts_16 : packetGroup_16.all (batchCompute 11) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_80
      · exact numerical_81
      · exact numerical_82
      · exact numerical_83
      · exact numerical_84
    )
  have parts_17 : packetGroup_17.all (batchCompute 11) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_85
      · exact numerical_86
      · exact numerical_87
      · exact numerical_88
      · exact numerical_89
    )
  simp only [packetGroups,List.all_cons,List.all_nil,parts_0, parts_1, parts_2, parts_3, parts_4, parts_5, parts_6, parts_7, parts_8, parts_9, parts_10, parts_11, parts_12, parts_13, parts_14, parts_15, parts_16, parts_17, Bool.and_self]

end PEqualNP.Lease125030FastLower.FirstOmitOne
