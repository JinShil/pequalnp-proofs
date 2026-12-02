import RefinedRoot
import BoundTransfers
import Core135805d7Data
import Core175805d6Data
import Cored3403cfData
import Cycle10Data
import Diagonal10Data
import Diagonal11Data
import PlainOneData
import FirstOmitOneData
import R5Support7df00001fData
import R5Support6db6c001bData
import R5Supporte79e40039Data
import R5Supportebae8003aData
import R5Supportdf7dc0037Data
import SecondOmitOneData
import Core3cf00000fData
import R5Support3cf3c000fData
import R5Supportefbec003bData
import R5Supportbefbc002fData
import R5Support7df7c001fData

namespace PEqualNP.Lease125030FastLower
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ReplaysCore135805d7 : Prop :=
  Core135805d7.roots.all (fun s => !reachRootRefined Core135805d7.permutations Core135805d7.roles Core135805d7.lanes
      Core135805d7.cell Core135805d7.target Core135805d7.neg Core135805d7.pairBits Core135805d7.guard Core135805d7.budget s) = true

theorem bound135805d7 (checked : ReplaysCore135805d7) :
    SubRefuteOneOf INP_ALL 0x135805d7 8 := by
  apply prove_submat_refined Core135805d7.Core135805d7_valid _ Core135805d7.legalSymmetries checked
  intro p member
  simp only [Core135805d7.lanes, Core135805d7.Core135805d7_lanes, List.mem_cons, List.not_mem_nil, or_false] at member

def ReplaysCore175805d6 : Prop :=
  Core175805d6.roots.all (fun s => !reachRootRefined Core175805d6.permutations Core175805d6.roles Core175805d6.lanes
      Core175805d6.cell Core175805d6.target Core175805d6.neg Core175805d6.pairBits Core175805d6.guard Core175805d6.budget s) = true

theorem bound175805d6 (checked : ReplaysCore175805d6) :
    SubRefuteOneOf INP_ALL 0x175805d6 8 := by
  apply prove_submat_refined Core175805d6.Core175805d6_valid _ Core175805d6.legalSymmetries checked
  intro p member
  simp only [Core175805d6.lanes, Core175805d6.Core175805d6_lanes, List.mem_cons, List.not_mem_nil, or_false] at member

def ReplaysCored3403cf : Prop :=
  Cored3403cf.roots.all (fun s => !reachRootRefined Cored3403cf.permutations Cored3403cf.roles Cored3403cf.lanes
      Cored3403cf.cell Cored3403cf.target Cored3403cf.neg Cored3403cf.pairBits Cored3403cf.guard Cored3403cf.budget s) = true

theorem boundd3403cf (checked : ReplaysCored3403cf) :
    SubRefuteOneOf INP_ALL 0xd3403cf 8 := by
  apply prove_submat_refined Cored3403cf.Cored3403cf_valid _ Cored3403cf.legalSymmetries checked
  intro p member
  simp only [Cored3403cf.lanes, Cored3403cf.Cored3403cf_lanes, List.mem_cons, List.not_mem_nil, or_false] at member

theorem boundb3c03cb (known : SubRefuteOneOf INP_ALL 0xd3403cf 8) :
    SubRefuteOneOf INP_ALL 0xb3c03cb 8 :=
  transfer_b3c03cb known

def ReplaysCycle10 : Prop :=
  Cycle10.roots.all (fun s => !reachRootRefined Cycle10.permutations Cycle10.roles Cycle10.lanes
      Cycle10.cell Cycle10.target Cycle10.neg Cycle10.pairBits Cycle10.guard Cycle10.budget s) = true

theorem boundf3c03cf (checked : ReplaysCycle10)
    (cut_0 : SubRefuteOneOf INP_ALL 0xd3403cf 8)
    (cut_1 : SubRefuteOneOf INP_ALL 0xb3c03cb 8) :
    SubRefuteOneOf INP_ALL 0xf3c03cf 9 := by
  apply prove_submat_refined Cycle10.Cycle10_valid _ Cycle10.legalSymmetries checked
  intro p member
  simp only [Cycle10.lanes, Cycle10.Cycle10_lanes, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact cut_0
  · exact cut_1

def ReplaysDiagonal10 : Prop :=
  Diagonal10.roots.all (fun s => !reachRootRefined Diagonal10.permutations Diagonal10.roles Diagonal10.lanes
      Diagonal10.cell Diagonal10.target Diagonal10.neg Diagonal10.pairBits Diagonal10.guard Diagonal10.budget s) = true

theorem bound175c05d7 (checked : ReplaysDiagonal10)
    (cut_0 : SubRefuteOneOf INP_ALL 0x135805d7 8)
    (cut_1 : SubRefuteOneOf INP_ALL 0x175805d6 8) :
    SubRefuteOneOf INP_ALL 0x175c05d7 9 := by
  apply prove_submat_refined Diagonal10.Diagonal10_valid _ Diagonal10.legalSymmetries checked
  intro p member
  simp only [Diagonal10.lanes, Diagonal10.Diagonal10_lanes, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact cut_0
  · exact cut_1

theorem bound1e78079e (known : SubRefuteOneOf INP_ALL 0x175c05d7 9) :
    SubRefuteOneOf INP_ALL 0x1e78079e 9 :=
  transport_restricted_bound [(31,34), (31,32), (30,33), (25,28), (25,26), (24,27), (13,16), (13,14), (12,15), (5,11), (5,23), (4,8), (4,19), (2,7), (2,22), (1,10), (1,20), (0,9), (0,18), (0,3), (0,6), (0,21)] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) known

theorem bound1d74075d (known : SubRefuteOneOf INP_ALL 0x175c05d7 9) :
    SubRefuteOneOf INP_ALL 0x1d74075d 9 :=
  transport_restricted_bound [(31,33), (30,32), (13,15), (12,14), (11,29), (10,28), (9,25), (8,24), (7,27), (6,26), (5,23), (4,22), (3,19), (2,18), (1,21), (0,20)] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) known

theorem bound1b6c06db (known : SubRefuteOneOf INP_ALL 0x175c05d7 9) :
    SubRefuteOneOf INP_ALL 0x1b6c06db 9 :=
  transport_restricted_bound [(32,33), (30,31), (20,21), (18,19), (14,15), (12,13), (11,29), (10,28), (9,26), (8,27), (7,24), (6,25), (2,3), (0,1)] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) known

def ReplaysDiagonal11 : Prop :=
  Diagonal11.roots.all (fun s => !reachRootRefined Diagonal11.permutations Diagonal11.roles Diagonal11.lanes
      Diagonal11.cell Diagonal11.target Diagonal11.neg Diagonal11.pairBits Diagonal11.guard Diagonal11.budget s) = true

theorem bound175d75d7NoRowTwo (checked : ReplaysDiagonal11)
    (cut_0 : SubRefuteOneOf rawNoR2 0x175c05d7 9)
    (cut_1 : SubRefuteOneOf rawNoR2 0x175805d6 8)
    (cut_2 : SubRefuteOneOf rawNoR2 0x135805d7 8) :
    SubRefuteOneOf rawNoR2 0x175d75d7 10 := by
  apply prove_submat_refined Diagonal11.Diagonal11_valid _ Diagonal11.legalSymmetries checked
  intro p member
  simp only [Diagonal11.lanes, Diagonal11.Diagonal11_lanes, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact cut_0
  · exact cut_1
  · exact cut_2

theorem bound1e79e79eNoRowTwo (known : SubRefuteOneOf rawNoR2 0x175d75d7 10) :
    SubRefuteOneOf rawNoR2 0x1e79e79e 10 :=
  transport_restricted_bound [(31,34), (31,32), (30,33), (25,28), (25,26), (24,27), (13,16), (13,14), (12,15), (5,11), (5,23), (4,8), (4,19), (2,7), (2,22), (1,10), (1,20), (0,9), (0,18), (0,3), (0,6), (0,21)] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) known

theorem bound1d75d75dNoRowTwo (known : SubRefuteOneOf rawNoR2 0x175d75d7 10) :
    SubRefuteOneOf rawNoR2 0x1d75d75d 10 :=
  transport_restricted_bound [(31,33), (30,32), (13,15), (12,14), (11,29), (10,28), (9,25), (8,24), (7,27), (6,26), (5,23), (4,22), (3,19), (2,18), (1,21), (0,20)] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) known

theorem bound1b6db6dbNoRowTwo (known : SubRefuteOneOf rawNoR2 0x175d75d7 10) :
    SubRefuteOneOf rawNoR2 0x1b6db6db 10 :=
  transport_restricted_bound [(32,33), (30,31), (20,21), (18,19), (14,15), (12,13), (11,29), (10,28), (9,26), (8,27), (7,24), (6,25), (2,3), (0,1)] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) known

def ReplaysPlainOne : Prop :=
  PlainOne.roots.all (fun s => !reachRootRefined PlainOne.permutations PlainOne.roles PlainOne.lanes
      PlainOne.cell PlainOne.target PlainOne.neg PlainOne.pairBits PlainOne.guard PlainOne.budget s) = true

theorem bound1f7c07df (checked : ReplaysPlainOne)
    (cut_0 : SubRefuteOneOf INP_ALL 0x1e78079e 9)
    (cut_1 : SubRefuteOneOf INP_ALL 0x1d74075d 9)
    (cut_2 : SubRefuteOneOf INP_ALL 0x1b6c06db 9)
    (cut_3 : SubRefuteOneOf INP_ALL 0x175c05d7 9)
    (cut_4 : SubRefuteOneOf INP_ALL 0xf3c03cf 9) :
    SubRefuteOneOf INP_ALL 0x1f7c07df 11 := by
  apply prove_submat_refined PlainOne.PlainOne_valid _ PlainOne.legalSymmetries checked
  intro p member
  simp only [PlainOne.lanes, PlainOne.PlainOne_lanes, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact cut_0
  · exact cut_1
  · exact cut_2
  · exact cut_3
  · exact cut_4

def ReplaysFirstOmitOne : Prop :=
  FirstOmitOne.roots.all (fun s => !reachRootRefined FirstOmitOne.permutations FirstOmitOne.roles FirstOmitOne.lanes
      FirstOmitOne.cell FirstOmitOne.target FirstOmitOne.neg FirstOmitOne.pairBits FirstOmitOne.guard FirstOmitOne.budget s) = true

theorem bound1f7df7dfNoRowTwo (checked : ReplaysFirstOmitOne)
    (cut_0 : SubRefuteOneOf rawNoR2 0x1f7c07df 11)
    (cut_1 : SubRefuteOneOf rawNoR2 0x1e78079e 9)
    (cut_2 : SubRefuteOneOf rawNoR2 0x1d74075d 9)
    (cut_3 : SubRefuteOneOf rawNoR2 0x1b6c06db 9)
    (cut_4 : SubRefuteOneOf rawNoR2 0x175c05d7 9)
    (cut_5 : SubRefuteOneOf rawNoR2 0xf3c03cf 9)
    (cut_6 : SubRefuteOneOf rawNoR2 0x1e79e79e 10)
    (cut_7 : SubRefuteOneOf rawNoR2 0x1d75d75d 10)
    (cut_8 : SubRefuteOneOf rawNoR2 0x1b6db6db 10)
    (cut_9 : SubRefuteOneOf rawNoR2 0x175d75d7 10) :
    SubRefuteOneOf rawNoR2 0x1f7df7df 12 := by
  apply prove_submat_refined FirstOmitOne.FirstOmitOne_valid _ FirstOmitOne.legalSymmetries checked
  intro p member
  simp only [FirstOmitOne.lanes, FirstOmitOne.FirstOmitOne_lanes, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cut_0
  · exact cut_1
  · exact cut_2
  · exact cut_3
  · exact cut_4
  · exact cut_5
  · exact cut_6
  · exact cut_7
  · exact cut_8
  · exact cut_9

def ReplaysCore3cf00000f : Prop :=
  Core3cf00000f.roots.all (fun s => !reachRootRefined Core3cf00000f.permutations Core3cf00000f.roles Core3cf00000f.lanes
      Core3cf00000f.cell Core3cf00000f.target Core3cf00000f.neg Core3cf00000f.pairBits Core3cf00000f.guard Core3cf00000f.budget s) = true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedCore3cf00000f : ReplaysCore3cf00000f :=
  expandRefined Core3cf00000f.permutations Core3cf00000f.roles Core3cf00000f.lanes Core3cf00000f.cell Core3cf00000f.target
    Core3cf00000f.neg Core3cf00000f.pairBits Core3cf00000f.guard 5 Core3cf00000f.roots Core3cf00000f.labelCheck (by decide +kernel)

theorem bound3cf00000fNoRowFive (checked : ReplaysCore3cf00000f) :
    SubRefuteOneOf rawNoR5 0x3cf00000f 8 := by
  apply prove_submat_refined Core3cf00000f.Core3cf00000f_valid _ Core3cf00000f.legalSymmetries checked
  intro p member
  simp only [Core3cf00000f.lanes, Core3cf00000f.Core3cf00000f_lanes, List.mem_cons, List.not_mem_nil, or_false] at member

theorem boundaeb00002bNoRowFive (known : SubRefuteOneOf rawNoR5 0x3cf00000f 8) :
    SubRefuteOneOf rawNoR5 0xaeb00002b 8 :=
  transfer_aeb00002b known

theorem boundaebac002b (known : SubRefuteOneOf INP_ALL 0x175c05d7 9) :
    SubRefuteOneOf INP_ALL 0xaebac002b 9 :=
  transfer_aebac002b known

theorem boundaeba40029 (known : SubRefuteOneOf INP_ALL 0x175805d6 8) :
    SubRefuteOneOf INP_ALL 0xaeba40029 8 :=
  transfer_aeba40029 known

theorem bound8eba4002b (known : SubRefuteOneOf INP_ALL 0x135805d7 8) :
    SubRefuteOneOf INP_ALL 0x8eba4002b 8 :=
  transfer_8eba4002b known

def ReplaysR5Support3cf3c000f : Prop :=
  R5Support3cf3c000f.roots.all (fun s => !reachRootRefined R5Support3cf3c000f.permutations R5Support3cf3c000f.roles R5Support3cf3c000f.lanes
      R5Support3cf3c000f.cell R5Support3cf3c000f.target R5Support3cf3c000f.neg R5Support3cf3c000f.pairBits R5Support3cf3c000f.guard R5Support3cf3c000f.budget s) = true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedR5Support3cf3c000f : ReplaysR5Support3cf3c000f :=
  expandRefined R5Support3cf3c000f.permutations R5Support3cf3c000f.roles R5Support3cf3c000f.lanes R5Support3cf3c000f.cell R5Support3cf3c000f.target
    R5Support3cf3c000f.neg R5Support3cf3c000f.pairBits R5Support3cf3c000f.guard 6 R5Support3cf3c000f.roots R5Support3cf3c000f.labelCheck (by decide +kernel)

theorem bound3cf3c000fNoRowFive (checked : ReplaysR5Support3cf3c000f)
    (cut_0 : SubRefuteOneOf rawNoR5 0x3cf00000f 8) :
    SubRefuteOneOf rawNoR5 0x3cf3c000f 9 := by
  apply prove_submat_refined R5Support3cf3c000f.R5Support3cf3c000f_valid _ R5Support3cf3c000f.legalSymmetries checked
  intro p member
  simp only [R5Support3cf3c000f.lanes, R5Support3cf3c000f.R5Support3cf3c000f_lanes, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl
  · exact cut_0

def ReplaysR5Support7df00001f : Prop :=
  R5Support7df00001f.roots.all (fun s => !reachRootRefined R5Support7df00001f.permutations R5Support7df00001f.roles R5Support7df00001f.lanes
      R5Support7df00001f.cell R5Support7df00001f.target R5Support7df00001f.neg R5Support7df00001f.pairBits R5Support7df00001f.guard R5Support7df00001f.budget s) = true

theorem bound7df00001fNoRowFive (checked : ReplaysR5Support7df00001f)
    (cut_0 : SubRefuteOneOf rawNoR5 0x3cf00000f 8) :
    SubRefuteOneOf rawNoR5 0x7df00001f 9 := by
  apply prove_submat_refined R5Support7df00001f.R5Support7df00001f_valid _ R5Support7df00001f.legalSymmetries checked
  intro p member
  simp only [R5Support7df00001f.lanes, R5Support7df00001f.R5Support7df00001f_lanes, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl
  · exact cut_0

theorem boundefb00003bNoRowFive (known : SubRefuteOneOf rawNoR5 0x7df00001f 9) :
    SubRefuteOneOf rawNoR5 0xefb00003b 9 :=
  transport_restricted_bound [(32,35), (26,29), (20,23), (14,17), (8,11), (2,5)] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) known

def ReplaysR5Support6db6c001b : Prop :=
  R5Support6db6c001b.roots.all (fun s => !reachRootRefined R5Support6db6c001b.permutations R5Support6db6c001b.roles R5Support6db6c001b.lanes
      R5Support6db6c001b.cell R5Support6db6c001b.target R5Support6db6c001b.neg R5Support6db6c001b.pairBits R5Support6db6c001b.guard R5Support6db6c001b.budget s) = true

theorem bound6db6c001bNoRowFive (checked : ReplaysR5Support6db6c001b) :
    SubRefuteOneOf rawNoR5 0x6db6c001b 9 := by
  apply prove_submat_refined R5Support6db6c001b.R5Support6db6c001b_valid _ R5Support6db6c001b.legalSymmetries checked
  intro p member
  simp only [R5Support6db6c001b.lanes, R5Support6db6c001b.R5Support6db6c001b_lanes, List.mem_cons, List.not_mem_nil, or_false] at member

def ReplaysR5Supporte79e40039 : Prop :=
  R5Supporte79e40039.roots.all (fun s => !reachRootRefined R5Supporte79e40039.permutations R5Supporte79e40039.roles R5Supporte79e40039.lanes
      R5Supporte79e40039.cell R5Supporte79e40039.target R5Supporte79e40039.neg R5Supporte79e40039.pairBits R5Supporte79e40039.guard R5Supporte79e40039.budget s) = true

theorem bounde79e40039NoRowFive (checked : ReplaysR5Supporte79e40039) :
    SubRefuteOneOf rawNoR5 0xe79e40039 9 := by
  apply prove_submat_refined R5Supporte79e40039.R5Supporte79e40039_valid _ R5Supporte79e40039.legalSymmetries checked
  intro p member
  simp only [R5Supporte79e40039.lanes, R5Supporte79e40039.R5Supporte79e40039_lanes, List.mem_cons, List.not_mem_nil, or_false] at member

def ReplaysR5Supportebae8003a : Prop :=
  R5Supportebae8003a.roots.all (fun s => !reachRootRefined R5Supportebae8003a.permutations R5Supportebae8003a.roles R5Supportebae8003a.lanes
      R5Supportebae8003a.cell R5Supportebae8003a.target R5Supportebae8003a.neg R5Supportebae8003a.pairBits R5Supportebae8003a.guard R5Supportebae8003a.budget s) = true

theorem boundebae8003aNoRowFive (checked : ReplaysR5Supportebae8003a) :
    SubRefuteOneOf rawNoR5 0xebae8003a 9 := by
  apply prove_submat_refined R5Supportebae8003a.R5Supportebae8003a_valid _ R5Supportebae8003a.legalSymmetries checked
  intro p member
  simp only [R5Supportebae8003a.lanes, R5Supportebae8003a.R5Supportebae8003a_lanes, List.mem_cons, List.not_mem_nil, or_false] at member

def ReplaysR5Supportdf7dc0037 : Prop :=
  R5Supportdf7dc0037.roots.all (fun s => !reachRootRefined R5Supportdf7dc0037.permutations R5Supportdf7dc0037.roles R5Supportdf7dc0037.lanes
      R5Supportdf7dc0037.cell R5Supportdf7dc0037.target R5Supportdf7dc0037.neg R5Supportdf7dc0037.pairBits R5Supportdf7dc0037.guard R5Supportdf7dc0037.budget s) = true

theorem bounddf7dc0037NoRowFive (checked : ReplaysR5Supportdf7dc0037) :
    SubRefuteOneOf rawNoR5 0xdf7dc0037 10 := by
  apply prove_submat_refined R5Supportdf7dc0037.R5Supportdf7dc0037_valid _ R5Supportdf7dc0037.legalSymmetries checked
  intro p member
  simp only [R5Supportdf7dc0037.lanes, R5Supportdf7dc0037.R5Supportdf7dc0037_lanes, List.mem_cons, List.not_mem_nil, or_false] at member

def ReplaysR5Supportefbec003b : Prop :=
  R5Supportefbec003b.roots.all (fun s => !reachRootRefined R5Supportefbec003b.permutations R5Supportefbec003b.roles R5Supportefbec003b.lanes
      R5Supportefbec003b.cell R5Supportefbec003b.target R5Supportefbec003b.neg R5Supportefbec003b.pairBits R5Supportefbec003b.guard R5Supportefbec003b.budget s) = true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedR5Supportefbec003b : ReplaysR5Supportefbec003b :=
  expandRefined R5Supportefbec003b.permutations R5Supportefbec003b.roles R5Supportefbec003b.lanes R5Supportefbec003b.cell R5Supportefbec003b.target
    R5Supportefbec003b.neg R5Supportefbec003b.pairBits R5Supportefbec003b.guard 7 R5Supportefbec003b.roots R5Supportefbec003b.labelCheck (by decide +kernel)

theorem boundefbec003bNoRowFive (checked : ReplaysR5Supportefbec003b)
    (cut_0 : SubRefuteOneOf rawNoR5 0xebae8003a 9)
    (cut_1 : SubRefuteOneOf rawNoR5 0xe79e40039 9)
    (cut_2 : SubRefuteOneOf rawNoR5 0xaebac002b 9)
    (cut_3 : SubRefuteOneOf rawNoR5 0x6db6c001b 9)
    (cut_4 : SubRefuteOneOf rawNoR5 0xefb00003b 9)
    (cut_5 : SubRefuteOneOf rawNoR5 0xaeb00002b 8)
    (cut_6 : SubRefuteOneOf rawNoR5 0xaeba40029 8)
    (cut_7 : SubRefuteOneOf rawNoR5 0x8eba4002b 8) :
    SubRefuteOneOf rawNoR5 0xefbec003b 10 := by
  apply prove_submat_refined R5Supportefbec003b.R5Supportefbec003b_valid _ R5Supportefbec003b.legalSymmetries checked
  intro p member
  simp only [R5Supportefbec003b.lanes, R5Supportefbec003b.R5Supportefbec003b_lanes, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cut_0
  · exact cut_1
  · exact cut_2
  · exact cut_3
  · exact cut_4
  · exact cut_5
  · exact cut_6
  · exact cut_7

def ReplaysR5Supportbefbc002f : Prop :=
  R5Supportbefbc002f.roots.all (fun s => !reachRootRefined R5Supportbefbc002f.permutations R5Supportbefbc002f.roles R5Supportbefbc002f.lanes
      R5Supportbefbc002f.cell R5Supportbefbc002f.target R5Supportbefbc002f.neg R5Supportbefbc002f.pairBits R5Supportbefbc002f.guard R5Supportbefbc002f.budget s) = true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedR5Supportbefbc002f : ReplaysR5Supportbefbc002f :=
  expandRefined R5Supportbefbc002f.permutations R5Supportbefbc002f.roles R5Supportbefbc002f.lanes R5Supportbefbc002f.cell R5Supportbefbc002f.target
    R5Supportbefbc002f.neg R5Supportbefbc002f.pairBits R5Supportbefbc002f.guard 7 R5Supportbefbc002f.roots R5Supportbefbc002f.labelCheck (by decide +kernel)

theorem boundbefbc002fNoRowFive (checked : ReplaysR5Supportbefbc002f)
    (cut_0 : SubRefuteOneOf rawNoR5 0xaebac002b 9)
    (cut_1 : SubRefuteOneOf rawNoR5 0x3cf3c000f 9)
    (cut_2 : SubRefuteOneOf rawNoR5 0xaeb00002b 8)
    (cut_3 : SubRefuteOneOf rawNoR5 0x3cf00000f 8)
    (cut_4 : SubRefuteOneOf rawNoR5 0xaeba40029 8)
    (cut_5 : SubRefuteOneOf rawNoR5 0x8eba4002b 8) :
    SubRefuteOneOf rawNoR5 0xbefbc002f 10 := by
  apply prove_submat_refined R5Supportbefbc002f.R5Supportbefbc002f_valid _ R5Supportbefbc002f.legalSymmetries checked
  intro p member
  simp only [R5Supportbefbc002f.lanes, R5Supportbefbc002f.R5Supportbefbc002f_lanes, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cut_0
  · exact cut_1
  · exact cut_2
  · exact cut_3
  · exact cut_4
  · exact cut_5

def ReplaysR5Support7df7c001f : Prop :=
  R5Support7df7c001f.roots.all (fun s => !reachRootRefined R5Support7df7c001f.permutations R5Support7df7c001f.roles R5Support7df7c001f.lanes
      R5Support7df7c001f.cell R5Support7df7c001f.target R5Support7df7c001f.neg R5Support7df7c001f.pairBits R5Support7df7c001f.guard R5Support7df7c001f.budget s) = true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedR5Support7df7c001f : ReplaysR5Support7df7c001f :=
  expandRefined R5Support7df7c001f.permutations R5Support7df7c001f.roles R5Support7df7c001f.lanes R5Support7df7c001f.cell R5Support7df7c001f.target
    R5Support7df7c001f.neg R5Support7df7c001f.pairBits R5Support7df7c001f.guard 7 R5Support7df7c001f.roots R5Support7df7c001f.labelCheck (by decide +kernel)

theorem bound7df7c001fNoRowFive (checked : ReplaysR5Support7df7c001f)
    (cut_0 : SubRefuteOneOf rawNoR5 0x6db6c001b 9)
    (cut_1 : SubRefuteOneOf rawNoR5 0x3cf3c000f 9)
    (cut_2 : SubRefuteOneOf rawNoR5 0x7df00001f 9)
    (cut_3 : SubRefuteOneOf rawNoR5 0x3cf00000f 8) :
    SubRefuteOneOf rawNoR5 0x7df7c001f 10 := by
  apply prove_submat_refined R5Support7df7c001f.R5Support7df7c001f_valid _ R5Support7df7c001f.legalSymmetries checked
  intro p member
  simp only [R5Support7df7c001f.lanes, R5Support7df7c001f.R5Support7df7c001f_lanes, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact cut_0
  · exact cut_1
  · exact cut_2
  · exact cut_3

def ReplaysSecondOmitOne : Prop :=
  SecondOmitOne.roots.all (fun s => !reachRootRefined SecondOmitOne.permutations SecondOmitOne.roles SecondOmitOne.lanes
      SecondOmitOne.cell SecondOmitOne.target SecondOmitOne.neg SecondOmitOne.pairBits SecondOmitOne.guard SecondOmitOne.budget s) = true

theorem boundffffc003fNoRowFive (checked : ReplaysSecondOmitOne)
    (cut_0 : SubRefuteOneOf rawNoR5 0xefbec003b 10)
    (cut_1 : SubRefuteOneOf rawNoR5 0xdf7dc0037 10)
    (cut_2 : SubRefuteOneOf rawNoR5 0xbefbc002f 10)
    (cut_3 : SubRefuteOneOf rawNoR5 0x7df7c001f 10)
    (cut_4 : SubRefuteOneOf rawNoR5 0xebae8003a 9)
    (cut_5 : SubRefuteOneOf rawNoR5 0xe79e40039 9)
    (cut_6 : SubRefuteOneOf rawNoR5 0xaebac002b 9)
    (cut_7 : SubRefuteOneOf rawNoR5 0x6db6c001b 9)
    (cut_8 : SubRefuteOneOf rawNoR5 0x3cf3c000f 9)
    (cut_9 : SubRefuteOneOf rawNoR5 0xefb00003b 9)
    (cut_10 : SubRefuteOneOf rawNoR5 0x7df00001f 9)
    (cut_11 : SubRefuteOneOf rawNoR5 0xaeb00002b 8)
    (cut_12 : SubRefuteOneOf rawNoR5 0x3cf00000f 8)
    (cut_13 : SubRefuteOneOf rawNoR5 0xaeba40029 8)
    (cut_14 : SubRefuteOneOf rawNoR5 0x8eba4002b 8) :
    SubRefuteOneOf rawNoR5 0xffffc003f 12 := by
  apply prove_submat_refined SecondOmitOne.SecondOmitOne_valid _ SecondOmitOne.legalSymmetries checked
  intro p member
  simp only [SecondOmitOne.lanes, SecondOmitOne.SecondOmitOne_lanes, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cut_0
  · exact cut_1
  · exact cut_2
  · exact cut_3
  · exact cut_4
  · exact cut_5
  · exact cut_6
  · exact cut_7
  · exact cut_8
  · exact cut_9
  · exact cut_10
  · exact cut_11
  · exact cut_12
  · exact cut_13
  · exact cut_14

set_option maxHeartbeats 0 in
theorem checkedLower
    (checkedCore135805d7 : ReplaysCore135805d7)
    (checkedCore175805d6 : ReplaysCore175805d6)
    (checkedCored3403cf : ReplaysCored3403cf)
    (checkedCycle10 : ReplaysCycle10)
    (checkedDiagonal10 : ReplaysDiagonal10)
    (checkedDiagonal11 : ReplaysDiagonal11)
    (checkedPlainOne : ReplaysPlainOne)
    (checkedFirstOmitOne : ReplaysFirstOmitOne)
    (checkedR5Support7df00001f : ReplaysR5Support7df00001f)
    (checkedR5Support6db6c001b : ReplaysR5Support6db6c001b)
    (checkedR5Supporte79e40039 : ReplaysR5Supporte79e40039)
    (checkedR5Supportebae8003a : ReplaysR5Supportebae8003a)
    (checkedR5Supportdf7dc0037 : ReplaysR5Supportdf7dc0037)
    (checkedSecondOmitOne : ReplaysSecondOmitOne) :
    ∀ C : Circuit, FanInTwo C → NestedCover.ReadsBack 12 C →
      PEqualNP.NotBracket.notCount C ≤ 1 →
      PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 19491975612 (6*i.val+j.val)) C →
      15 ≤ C.size := by
  intro C basis reads one valid
  have verified_bound135805d7 := bound135805d7 checkedCore135805d7
  have verified_bound175805d6 := bound175805d6 checkedCore175805d6
  have verified_boundd3403cf := boundd3403cf checkedCored3403cf
  have verified_boundb3c03cb := boundb3c03cb (verified_boundd3403cf)
  have verified_boundf3c03cf := boundf3c03cf checkedCycle10 (verified_boundd3403cf) (verified_boundb3c03cb)
  have verified_bound175c05d7 := bound175c05d7 checkedDiagonal10 (verified_bound135805d7) (verified_bound175805d6)
  have verified_bound1e78079e := bound1e78079e (verified_bound175c05d7)
  have verified_bound1d74075d := bound1d74075d (verified_bound175c05d7)
  have verified_bound1b6c06db := bound1b6c06db (verified_bound175c05d7)
  have verified_bound175d75d7NoRowTwo := bound175d75d7NoRowTwo checkedDiagonal11 (remove_row_two_bound (verified_bound175c05d7)) (remove_row_two_bound (verified_bound175805d6)) (remove_row_two_bound (verified_bound135805d7))
  have verified_bound1e79e79eNoRowTwo := bound1e79e79eNoRowTwo (verified_bound175d75d7NoRowTwo)
  have verified_bound1d75d75dNoRowTwo := bound1d75d75dNoRowTwo (verified_bound175d75d7NoRowTwo)
  have verified_bound1b6db6dbNoRowTwo := bound1b6db6dbNoRowTwo (verified_bound175d75d7NoRowTwo)
  have verified_bound1f7c07df := bound1f7c07df checkedPlainOne (verified_bound1e78079e) (verified_bound1d74075d) (verified_bound1b6c06db) (verified_bound175c05d7) (verified_boundf3c03cf)
  have verified_bound1f7df7dfNoRowTwo := bound1f7df7dfNoRowTwo checkedFirstOmitOne (remove_row_two_bound (verified_bound1f7c07df)) (remove_row_two_bound (verified_bound1e78079e)) (remove_row_two_bound (verified_bound1d74075d)) (remove_row_two_bound (verified_bound1b6c06db)) (remove_row_two_bound (verified_bound175c05d7)) (remove_row_two_bound (verified_boundf3c03cf)) (verified_bound1e79e79eNoRowTwo) (verified_bound1d75d75dNoRowTwo) (verified_bound1b6db6dbNoRowTwo) (verified_bound175d75d7NoRowTwo)
  have verified_bound3cf00000fNoRowFive := bound3cf00000fNoRowFive certifiedCore3cf00000f
  have verified_boundaeb00002bNoRowFive := boundaeb00002bNoRowFive (verified_bound3cf00000fNoRowFive)
  have verified_boundaebac002b := boundaebac002b (verified_bound175c05d7)
  have verified_boundaeba40029 := boundaeba40029 (verified_bound175805d6)
  have verified_bound8eba4002b := bound8eba4002b (verified_bound135805d7)
  have verified_bound3cf3c000fNoRowFive := bound3cf3c000fNoRowFive certifiedR5Support3cf3c000f (verified_bound3cf00000fNoRowFive)
  have verified_bound7df00001fNoRowFive := bound7df00001fNoRowFive checkedR5Support7df00001f (verified_bound3cf00000fNoRowFive)
  have verified_boundefb00003bNoRowFive := boundefb00003bNoRowFive (verified_bound7df00001fNoRowFive)
  have verified_bound6db6c001bNoRowFive := bound6db6c001bNoRowFive checkedR5Support6db6c001b
  have verified_bounde79e40039NoRowFive := bounde79e40039NoRowFive checkedR5Supporte79e40039
  have verified_boundebae8003aNoRowFive := boundebae8003aNoRowFive checkedR5Supportebae8003a
  have verified_bounddf7dc0037NoRowFive := bounddf7dc0037NoRowFive checkedR5Supportdf7dc0037
  have verified_boundefbec003bNoRowFive := boundefbec003bNoRowFive certifiedR5Supportefbec003b (verified_boundebae8003aNoRowFive) (verified_bounde79e40039NoRowFive) (remove_row_five_bound (verified_boundaebac002b)) (verified_bound6db6c001bNoRowFive) (verified_boundefb00003bNoRowFive) (verified_boundaeb00002bNoRowFive) (remove_row_five_bound (verified_boundaeba40029)) (remove_row_five_bound (verified_bound8eba4002b))
  have verified_boundbefbc002fNoRowFive := boundbefbc002fNoRowFive certifiedR5Supportbefbc002f (remove_row_five_bound (verified_boundaebac002b)) (verified_bound3cf3c000fNoRowFive) (verified_boundaeb00002bNoRowFive) (verified_bound3cf00000fNoRowFive) (remove_row_five_bound (verified_boundaeba40029)) (remove_row_five_bound (verified_bound8eba4002b))
  have verified_bound7df7c001fNoRowFive := bound7df7c001fNoRowFive certifiedR5Support7df7c001f (verified_bound6db6c001bNoRowFive) (verified_bound3cf3c000fNoRowFive) (verified_bound7df00001fNoRowFive) (verified_bound3cf00000fNoRowFive)
  have verified_boundffffc003fNoRowFive := boundffffc003fNoRowFive checkedSecondOmitOne (verified_boundefbec003bNoRowFive) (verified_bounddf7dc0037NoRowFive) (verified_boundbefbc002fNoRowFive) (verified_bound7df7c001fNoRowFive) (verified_boundebae8003aNoRowFive) (verified_bounde79e40039NoRowFive) (remove_row_five_bound (verified_boundaebac002b)) (verified_bound6db6c001bNoRowFive) (verified_bound3cf3c000fNoRowFive) (verified_boundefb00003bNoRowFive) (verified_bound7df00001fNoRowFive) (verified_boundaeb00002bNoRowFive) (verified_bound3cf00000fNoRowFive) (remove_row_five_bound (verified_boundaeba40029)) (remove_row_five_bound (verified_bound8eba4002b))
  exact lower_from_restricted_cases verified_bound1f7c07df verified_bound1f7df7dfNoRowTwo verified_boundffffc003fNoRowFive C basis one valid

end PEqualNP.Lease125030FastLower
