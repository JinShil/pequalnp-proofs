import PlainOneIndivid0To10
import PlainOneIndivid100To110
import PlainOneIndivid10To20
import PlainOneIndivid110To120
import PlainOneIndivid120To130
import PlainOneIndivid130To140
import PlainOneIndivid140To150
import PlainOneIndivid150To160
import PlainOneIndivid160To170
import PlainOneIndivid170To180
import PlainOneIndivid180To190
import PlainOneIndivid190To200
import PlainOneIndivid200To210
import PlainOneIndivid20To30
import PlainOneIndivid230To234
import PlainOneIndivid30To40Direct
import PlainOneIndivid40To50
import PlainOneIndivid50To60
import PlainOneIndivid60To70
import PlainOneIndivid70To80
import PlainOneIndivid80To90
import PlainOneIndivid90To100
import PlainOnePackedData
import PlainOneSplitReplay210
import PlainOneSplitReplay211
import PlainOneSplitReplay212
import PlainOneSplitReplay213
import PlainOneSplitReplay214
import PlainOneSplitReplay215Assemble
import PlainOneSplitReplay216
import PlainOneSplitReplay217
import PlainOneSplitReplay218
import PlainOneSplitReplay219
import PlainOneSplitReplay220
import PlainOneSplitReplay221
import PlainOneSplitReplay222Assemble
import PlainOneSplitReplay223Assemble
import PlainOneSplitReplay224
import PlainOneSplitReplay225
import PlainOneSplitReplay226
import PlainOneSplitReplay227
import PlainOneSplitReplay228
import PlainOneSplitReplay229
import PlainOneSplitReplay37
import PlainOneSplitReplay39

namespace PEqualNP.Lease125030FastLower.PlainOne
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
  have parts_0 : packetGroup_0.all (batchCompute 10) = true :=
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
  have parts_1 : packetGroup_1.all (batchCompute 10) = true :=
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
  have parts_2 : packetGroup_2.all (batchCompute 10) = true :=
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
  have parts_3 : packetGroup_3.all (batchCompute 10) = true :=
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
  have parts_4 : packetGroup_4.all (batchCompute 10) = true :=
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
  have parts_5 : packetGroup_5.all (batchCompute 10) = true :=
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
  have parts_6 : packetGroup_6.all (batchCompute 10) = true :=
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
  have parts_7 : packetGroup_7.all (batchCompute 10) = true :=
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
  have parts_8 : packetGroup_8.all (batchCompute 10) = true :=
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
  have parts_9 : packetGroup_9.all (batchCompute 10) = true :=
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
  have parts_10 : packetGroup_10.all (batchCompute 10) = true :=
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
  have parts_11 : packetGroup_11.all (batchCompute 10) = true :=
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
  have parts_12 : packetGroup_12.all (batchCompute 10) = true :=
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
  have parts_13 : packetGroup_13.all (batchCompute 10) = true :=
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
  have parts_14 : packetGroup_14.all (batchCompute 10) = true :=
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
  have parts_15 : packetGroup_15.all (batchCompute 10) = true :=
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
  have parts_16 : packetGroup_16.all (batchCompute 10) = true :=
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
  have parts_17 : packetGroup_17.all (batchCompute 10) = true :=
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
  have parts_18 : packetGroup_18.all (batchCompute 10) = true :=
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
  have parts_19 : packetGroup_19.all (batchCompute 10) = true :=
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
  have parts_20 : packetGroup_20.all (batchCompute 10) = true :=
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
  have parts_21 : packetGroup_21.all (batchCompute 10) = true :=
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
  have parts_22 : packetGroup_22.all (batchCompute 10) = true :=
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
  have parts_23 : packetGroup_23.all (batchCompute 10) = true :=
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
  have parts_24 : packetGroup_24.all (batchCompute 10) = true :=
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
  have parts_25 : packetGroup_25.all (batchCompute 10) = true :=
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
  have parts_26 : packetGroup_26.all (batchCompute 10) = true :=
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
  have parts_27 : packetGroup_27.all (batchCompute 10) = true :=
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
  have parts_28 : packetGroup_28.all (batchCompute 10) = true :=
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
  have parts_29 : packetGroup_29.all (batchCompute 10) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_145
      · exact numerical_146
      · exact numerical_147
      · exact numerical_148
      · exact numerical_149
    )
  have parts_30 : packetGroup_30.all (batchCompute 10) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_150
      · exact numerical_151
      · exact numerical_152
      · exact numerical_153
      · exact numerical_154
    )
  have parts_31 : packetGroup_31.all (batchCompute 10) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_155
      · exact numerical_156
      · exact numerical_157
      · exact numerical_158
      · exact numerical_159
    )
  have parts_32 : packetGroup_32.all (batchCompute 10) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_160
      · exact numerical_161
      · exact numerical_162
      · exact numerical_163
      · exact numerical_164
    )
  have parts_33 : packetGroup_33.all (batchCompute 10) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_165
      · exact numerical_166
      · exact numerical_167
      · exact numerical_168
      · exact numerical_169
    )
  have parts_34 : packetGroup_34.all (batchCompute 10) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_170
      · exact numerical_171
      · exact numerical_172
      · exact numerical_173
      · exact numerical_174
    )
  have parts_35 : packetGroup_35.all (batchCompute 10) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_175
      · exact numerical_176
      · exact numerical_177
      · exact numerical_178
      · exact numerical_179
    )
  have parts_36 : packetGroup_36.all (batchCompute 10) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_180
      · exact numerical_181
      · exact numerical_182
      · exact numerical_183
      · exact numerical_184
    )
  have parts_37 : packetGroup_37.all (batchCompute 10) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_185
      · exact numerical_186
      · exact numerical_187
      · exact numerical_188
      · exact numerical_189
    )
  have parts_38 : packetGroup_38.all (batchCompute 10) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_190
      · exact numerical_191
      · exact numerical_192
      · exact numerical_193
      · exact numerical_194
    )
  have parts_39 : packetGroup_39.all (batchCompute 10) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_195
      · exact numerical_196
      · exact numerical_197
      · exact numerical_198
      · exact numerical_199
    )
  have parts_40 : packetGroup_40.all (batchCompute 10) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_200
      · exact numerical_201
      · exact numerical_202
      · exact numerical_203
      · exact numerical_204
    )
  have parts_41 : packetGroup_41.all (batchCompute 10) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_205
      · exact numerical_206
      · exact numerical_207
      · exact numerical_208
      · exact numerical_209
    )
  have parts_42 : packetGroup_42.all (batchCompute 10) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_210
      · exact numerical_211
      · exact numerical_212
      · exact numerical_213
      · exact numerical_214
    )
  have parts_43 : packetGroup_43.all (batchCompute 10) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_215
      · exact numerical_216
      · exact numerical_217
      · exact numerical_218
      · exact numerical_219
    )
  have parts_44 : packetGroup_44.all (batchCompute 10) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_220
      · exact numerical_221
      · exact numerical_222
      · exact numerical_223
      · exact numerical_224
    )
  have parts_45 : packetGroup_45.all (batchCompute 10) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 5 at ordinal
      interval_cases i
      · exact numerical_225
      · exact numerical_226
      · exact numerical_227
      · exact numerical_228
      · exact numerical_229
    )
  have parts_46 : packetGroup_46.all (batchCompute 10) = true :=
    checkedPositions _ _ (by
      intro i ordinal
      change i < 4 at ordinal
      interval_cases i
      · exact numerical_230
      · exact numerical_231
      · exact numerical_232
      · exact numerical_233
    )
  simp only [packetGroups,List.all_cons,List.all_nil,parts_0, parts_1, parts_2, parts_3, parts_4, parts_5, parts_6, parts_7, parts_8, parts_9, parts_10, parts_11, parts_12, parts_13, parts_14, parts_15, parts_16, parts_17, parts_18, parts_19, parts_20, parts_21, parts_22, parts_23, parts_24, parts_25, parts_26, parts_27, parts_28, parts_29, parts_30, parts_31, parts_32, parts_33, parts_34, parts_35, parts_36, parts_37, parts_38, parts_39, parts_40, parts_41, parts_42, parts_43, parts_44, parts_45, parts_46, Bool.and_self]

end PEqualNP.Lease125030FastLower.PlainOne
