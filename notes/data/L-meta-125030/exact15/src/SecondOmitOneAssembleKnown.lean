import SecondOmitOneIndivid100To110
import SecondOmitOneIndivid140To146
import SecondOmitOneIndivid20To30
import SecondOmitOneIndivid30To40
import SecondOmitOneIndivid40To50
import SecondOmitOneIndivid80To90
import SecondOmitOneIndivid90To100
import SecondOmitOnePackedData
import SecondOmitOnePartialDirect0
import SecondOmitOnePartialDirect1
import SecondOmitOneSplitReplay1
import SecondOmitOneSplitReplay117
import SecondOmitOneSplitReplay120
import SecondOmitOneSplitReplay121
import SecondOmitOneSplitReplay122
import SecondOmitOneSplitReplay123
import SecondOmitOneSplitReplay124
import SecondOmitOneSplitReplay125
import SecondOmitOneSplitReplay126
import SecondOmitOneSplitReplay127
import SecondOmitOneSplitReplay128
import SecondOmitOneSplitReplay129
import SecondOmitOneSplitReplay130
import SecondOmitOneSplitReplay131
import SecondOmitOneSplitReplay132
import SecondOmitOneSplitReplay133
import SecondOmitOneSplitReplay134
import SecondOmitOneSplitReplay135
import SecondOmitOneSplitReplay136
import SecondOmitOneSplitReplay137
import SecondOmitOneSplitReplay138
import SecondOmitOneSplitReplay139
import SecondOmitOneSplitReplay2
import SecondOmitOneSplitReplay3
import SecondOmitOneSplitReplay4
import SecondOmitOneSplitReplay5
import SecondOmitOneSplitReplay50
import SecondOmitOneSplitReplay51
import SecondOmitOneSplitReplay53
import SecondOmitOneSplitReplay55
import SecondOmitOneSplitReplay57
import SecondOmitOneSplitReplay58
import SecondOmitOneSplitReplay59
import SecondOmitOneSplitReplay6
import SecondOmitOneSplitReplay60
import SecondOmitOneSplitReplay61
import SecondOmitOneSplitReplay62
import SecondOmitOneSplitReplay63
import SecondOmitOneSplitReplay66
import SecondOmitOneSplitReplay68
import SecondOmitOneSplitReplay69
import SecondOmitOneSplitReplay7
import SecondOmitOneSplitReplay70
import SecondOmitOneSplitReplay71
import SecondOmitOneSplitReplay74
import SecondOmitOneSplitReplay75
import SecondOmitOneSplitReplay76
import SecondOmitOneSplitReplay77
import SecondOmitOneSplitReplay78
import SecondOmitOneSplitReplay79
import SecondOmitOneSplitReplay8
import SecondOmitOneSplitReplay9
import SecondOmitOneWindowSplit0
import SecondOmitOneWindowSplit11
import SecondOmitOneWindowSplit52
import SecondOmitOneWindowSplit54
import SecondOmitOneWindowSplit56
import SecondOmitOneWindowSplit64
import SecondOmitOneWindowSplit65Recovered
import SecondOmitOneWindowSplit67Recovered
import SecondOmitOneWindowSplit72
import SecondOmitOneWindowSplit73Recovered

namespace PEqualNP.Lease125030FastLower.SecondOmitOne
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
  have parts_18 : packetGroup_18.all (batchCompute 11) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_90
      · exact numerical_91
      · exact numerical_92
      · exact numerical_93
      · exact numerical_94
    )
  have parts_19 : packetGroup_19.all (batchCompute 11) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_95
      · exact numerical_96
      · exact numerical_97
      · exact numerical_98
      · exact numerical_99
    )
  have parts_20 : packetGroup_20.all (batchCompute 11) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_100
      · exact numerical_101
      · exact numerical_102
      · exact numerical_103
      · exact numerical_104
    )
  have parts_21 : packetGroup_21.all (batchCompute 11) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_105
      · exact numerical_106
      · exact numerical_107
      · exact numerical_108
      · exact numerical_109
    )
  have parts_22 : packetGroup_22.all (batchCompute 11) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_110
      · exact numerical_111
      · exact numerical_112
      · exact numerical_113
      · exact numerical_114
    )
  have parts_23 : packetGroup_23.all (batchCompute 11) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_115
      · exact numerical_116
      · exact numerical_117
      · exact numerical_118
      · exact numerical_119
    )
  have parts_24 : packetGroup_24.all (batchCompute 11) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_120
      · exact numerical_121
      · exact numerical_122
      · exact numerical_123
      · exact numerical_124
    )
  have parts_25 : packetGroup_25.all (batchCompute 11) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_125
      · exact numerical_126
      · exact numerical_127
      · exact numerical_128
      · exact numerical_129
    )
  have parts_26 : packetGroup_26.all (batchCompute 11) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_130
      · exact numerical_131
      · exact numerical_132
      · exact numerical_133
      · exact numerical_134
    )
  have parts_27 : packetGroup_27.all (batchCompute 11) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_135
      · exact numerical_136
      · exact numerical_137
      · exact numerical_138
      · exact numerical_139
    )
  have parts_28 : packetGroup_28.all (batchCompute 11) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_140
      · exact numerical_141
      · exact numerical_142
      · exact numerical_143
      · exact numerical_144
    )
  have parts_29 : packetGroup_29.all (batchCompute 11) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 1 at ordinal
      interval_cases i
      · exact numerical_145
    )
  simp only [packetGroups,List.all_cons,List.all_nil,parts_0, parts_1, parts_2, parts_3, parts_4, parts_5, parts_6, parts_7, parts_8, parts_9, parts_10, parts_11, parts_12, parts_13, parts_14, parts_15, parts_16, parts_17, parts_18, parts_19, parts_20, parts_21, parts_22, parts_23, parts_24, parts_25, parts_26, parts_27, parts_28, parts_29, Bool.and_self]

end PEqualNP.Lease125030FastLower.SecondOmitOne
