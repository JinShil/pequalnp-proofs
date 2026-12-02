import Diagonal11Data
import PackedFront
import RefinedRoot

namespace PEqualNP.Lease125030FastLower.Diagonal11
open PEqualNP.Lease125030FastLower
def frozenInputs : List Nat := [0x17, 0x5c0, 0x5c0000, 0x17000000, 0x1041041, 0x2082082, 0x4104104, 0x10410410]
def frozenBanks : List (Nat × List Nat) := [
  (0x175c05d7, [0x17, 0x5c0, 0x5c0000, 0x17000000, 0x1040041, 0x2080082, 0x4100104, 0x10400410]),
  (0x175805d6, [0x16, 0x5c0, 0x580000, 0x17000000, 0x1000040, 0x2080082, 0x4100104, 0x10400410]),
  (0x135805d7, [0x17, 0x5c0, 0x580000, 0x13000000, 0x1000041, 0x2080082, 0x100104, 0x10400410])
]

def unpacked (input : GatePacket) : Bool × St :=
  decodePacket Diagonal11_inputs cell target lanes input

abbrev batchCompute (k : Nat) (p : GatePacket) : Bool :=
  let s := unpacked p
  !runRefined frozenInputs frozenBanks lanes 12 8 cell target neg pairBits guard k s.1 s.2

abbrev refinedResult (root : St) : Bool := !reachRootRefined permutations roles lanes cell target neg pairBits guard budget root

lemma constants_checked (k : Nat) (packet : GatePacket) :
    batchCompute k packet =
      !fastRefined roles lanes cell target neg pairBits guard k (unpacked packet).1 (unpacked packet).2 := by
  have original : frozenInputs = listedInputs roles cell := by decide +kernel
  have ranked : frozenBanks = projectedBank roles lanes := by decide +kernel
  rw [batchCompute, original, ranked]
  rfl

theorem applyProof (validCuts : ∀ p ∈ lanes, SubRefuteOneOf roles p.1 (p.2-1))
    (checked : roots.all refinedResult = true) : SubRefuteOneOf roles cell budget :=
  prove_submat_refined Diagonal11_valid validCuts legalSymmetries checked

def packetGroup_0 : List GatePacket := [
  (false, 0x5d7, 0x21860, 0x765431),
  (false, 0x5d7, 0x21860, 0x765432),
  (false, 0x5d7, 0x21860, 0x7654321),
  (false, 0x5c0017, 0x21860, 0x765421)
]

def packetGroup_1 : List GatePacket := [
  (false, 0x5c0017, 0x21860, 0x765423),
  (false, 0x5c0017, 0x21860, 0x7654231),
  (false, 0x17000017, 0x21860, 0x765321),
  (false, 0x17000017, 0x21860, 0x765324)
]

def packetGroup_2 : List GatePacket := [
  (false, 0x17000017, 0x21860, 0x7653241),
  (false, 0x1, 0x21820, 0x7643251),
  (false, 0x1041057, 0x21860, 0x7643251),
  (false, 0x2, 0x21860, 0x7543261)
]

def packetGroup_3 : List GatePacket := [
  (false, 0x2082097, 0x21860, 0x7543261),
  (false, 0x4, 0x21860, 0x6543271),
  (false, 0x4104117, 0x21860, 0x65432),
  (false, 0x4104117, 0x21860, 0x654321)
]

def packetGroup_4 : List GatePacket := [
  (false, 0x4104117, 0x21860, 0x654327),
  (false, 0x4104117, 0x21860, 0x6543271),
  (false, 0x5c05c0, 0x21860, 0x765412),
  (false, 0x5c05c0, 0x21860, 0x765413)
]

def packetGroup_5 : List GatePacket := [
  (false, 0x5c05c0, 0x21860, 0x7654132),
  (false, 0x170005c0, 0x21860, 0x765312),
  (false, 0x170005c0, 0x21860, 0x765314),
  (false, 0x170005c0, 0x21860, 0x7653142)
]

def packetGroup_6 : List GatePacket := [
  (false, 0x40, 0x21860, 0x7643152),
  (false, 0x10415c1, 0x21860, 0x764312),
  (false, 0x10415c1, 0x21860, 0x7643152),
  (false, 0x80, 0x21860, 0x7543162)
]

def packetGroup_7 : List GatePacket := [
  (false, 0x20825c2, 0x21860, 0x754316),
  (false, 0x20825c2, 0x21860, 0x7543162),
  (false, 0x100, 0x21860, 0x6543172),
  (false, 0x41045c4, 0x21860, 0x654317)
]

def packetGroup_8 : List GatePacket := [
  (false, 0x41045c4, 0x21860, 0x6543172),
  (false, 0x175c0000, 0x21860, 0x765213),
  (false, 0x175c0000, 0x21860, 0x765214),
  (false, 0x175c0000, 0x21860, 0x7652143)
]

def packetGroup_9 : List GatePacket := [
  (false, 0x40000, 0x20820, 0x7642153),
  (false, 0x15c1041, 0x21860, 0x76421),
  (false, 0x15c1041, 0x21860, 0x764213),
  (false, 0x15c1041, 0x21860, 0x764215)
]

def packetGroup_10 : List GatePacket := [
  (false, 0x15c1041, 0x21860, 0x7642153),
  (false, 0x80000, 0x21860, 0x7542163),
  (false, 0x25c2082, 0x21860, 0x75421),
  (false, 0x25c2082, 0x21860, 0x754213)
]

def packetGroup_11 : List GatePacket := [
  (false, 0x25c2082, 0x21860, 0x754216),
  (false, 0x25c2082, 0x21860, 0x7542163),
  (false, 0x100000, 0x21860, 0x654217),
  (false, 0x100000, 0x21860, 0x6542173)
]

def packetGroup_12 : List GatePacket := [
  (false, 0x45c4104, 0x21860, 0x6542173),
  (false, 0x1000000, 0x21860, 0x7632154),
  (false, 0x17041041, 0x21860, 0x763215),
  (false, 0x17041041, 0x21860, 0x7632154)
]

def packetGroup_13 : List GatePacket := [
  (false, 0x2000000, 0x21860, 0x7532164),
  (false, 0x17082082, 0x21860, 0x753214),
  (false, 0x17082082, 0x21860, 0x7532164),
  (false, 0x4000000, 0x20860, 0x6532174)
]

def packetGroup_14 : List GatePacket := [
  (false, 0x17104104, 0x21860, 0x653214),
  (false, 0x17104104, 0x21860, 0x6532174),
  (false, 0x30c30c3, 0x21860, 0x743215),
  (false, 0x30c30c3, 0x21860, 0x743216)
]

def packetGroup_15 : List GatePacket := [
  (false, 0x30c30c3, 0x21860, 0x7432165),
  (false, 0x5145145, 0x21860, 0x643215),
  (false, 0x5145145, 0x21860, 0x643217),
  (false, 0x5145145, 0x21860, 0x6432175)
]

def packetGroup_16 : List GatePacket := [
  (false, 0x6186186, 0x21860, 0x543216),
  (false, 0x6186186, 0x21860, 0x543217),
  (false, 0x6186186, 0x21860, 0x5432176),
  (true, 0x175d75c0, 0x21860, 0x765432)
]

def packetGroup_17 : List GatePacket := [
  (true, 0x175d75c0, 0x21860, 0x7654321),
  (true, 0x175d7017, 0x21860, 0x765431),
  (true, 0x175d7017, 0x21860, 0x7654312),
  (true, 0x170175d7, 0x21860, 0x765421)
]

def packetGroup_18 : List GatePacket := [
  (true, 0x170175d7, 0x21860, 0x7654213),
  (true, 0x5d75d7, 0x21860, 0x765321),
  (true, 0x5d75d7, 0x21860, 0x7653214),
  (true, 0x16596596, 0x21860, 0x764321)
]

def packetGroup_19 : List GatePacket := [
  (true, 0x16596596, 0x21860, 0x7643215),
  (true, 0x15555555, 0x21860, 0x754321),
  (true, 0x15555555, 0x21860, 0x7543216),
  (true, 0x134d34d3, 0x21860, 0x654321)
]

def packetGroup_20 : List GatePacket := [
  (true, 0x134d34d3, 0x21860, 0x6543217),
  (false, 0x5d7, 0x21860, 0x865431),
  (false, 0x5d7, 0x21860, 0x865432),
  (false, 0x5d7, 0x21860, 0x8654321)
]

def packetGroup_21 : List GatePacket := [
  (false, 0x5c0017, 0x21860, 0x865421),
  (false, 0x5c0017, 0x21860, 0x865423),
  (false, 0x5c0017, 0x21860, 0x8654231),
  (false, 0x17000017, 0x21860, 0x865321)
]

def packetGroup_22 : List GatePacket := [
  (false, 0x17000017, 0x21860, 0x865324),
  (false, 0x17000017, 0x21860, 0x8653241),
  (false, 0x1, 0x21820, 0x8643251),
  (false, 0x1041057, 0x21860, 0x8643251)
]

def packetGroup_23 : List GatePacket := [
  (false, 0x2, 0x21860, 0x8543261),
  (false, 0x2082097, 0x21860, 0x8543261),
  (false, 0x10, 0x21860, 0x6543281),
  (false, 0x20825c2, 0x21860, 0x85431)
]

def packetGroup_24 : List GatePacket := [
  (false, 0x20825c2, 0x21860, 0x854312),
  (false, 0x20825c2, 0x21860, 0x854316),
  (false, 0x20825c2, 0x21860, 0x8543162),
  (false, 0x175c0000, 0x21860, 0x865213)
]

def packetGroup_25 : List GatePacket := [
  (false, 0x175c0000, 0x21860, 0x865214),
  (false, 0x175c0000, 0x21860, 0x8652143),
  (false, 0x40000, 0x20820, 0x8642153),
  (false, 0x15c1041, 0x21860, 0x864215)
]

def packetGroup_26 : List GatePacket := [
  (false, 0x15c1041, 0x21860, 0x8642153),
  (false, 0x80000, 0x21860, 0x8542163),
  (false, 0x25c2082, 0x21860, 0x854216),
  (false, 0x25c2082, 0x21860, 0x8542163)
]

def packetGroup_27 : List GatePacket := [
  (false, 0x1000000, 0x21860, 0x8632154),
  (false, 0x17041041, 0x21860, 0x863215),
  (false, 0x17041041, 0x21860, 0x8632154),
  (false, 0x2000000, 0x21860, 0x8532164)
]

def packetGroup_28 : List GatePacket := [
  (false, 0x17082082, 0x21860, 0x853214),
  (false, 0x17082082, 0x21860, 0x8532164),
  (false, 0x30c30c3, 0x21860, 0x843215),
  (false, 0x30c30c3, 0x21860, 0x843216)
]

def packetGroup_29 : List GatePacket := [
  (false, 0x30c30c3, 0x21860, 0x8432165),
  (false, 0x12492492, 0x21860, 0x543216),
  (false, 0x12492492, 0x21860, 0x543218),
  (false, 0x12492492, 0x21860, 0x5432186)
]

def packetGroup_30 : List GatePacket := [
  (true, 0x175d7017, 0x21860, 0x865431),
  (true, 0x175d7017, 0x21860, 0x8654312),
  (true, 0x170175d7, 0x21860, 0x865421),
  (true, 0x170175d7, 0x21860, 0x8654213)
]

def packetGroup_31 : List GatePacket := [
  (true, 0x5d75d7, 0x21860, 0x865321),
  (true, 0x5d75d7, 0x21860, 0x8653214),
  (true, 0x16596596, 0x21860, 0x864321),
  (true, 0x16596596, 0x21860, 0x8643215)
]

def packetGroup_32 : List GatePacket := [
  (true, 0x71c71c7, 0x21860, 0x654321),
  (true, 0x71c71c7, 0x21860, 0x6543218),
  (false, 0x5d7, 0x21860, 0x876431),
  (false, 0x5d7, 0x21860, 0x876432)
]

def packetGroup_33 : List GatePacket := [
  (false, 0x5d7, 0x21860, 0x8764321),
  (false, 0x5c0017, 0x21860, 0x876421),
  (false, 0x5c0017, 0x21860, 0x876423),
  (false, 0x5c0017, 0x21860, 0x8764231)
]

def packetGroup_34 : List GatePacket := [
  (false, 0x17000017, 0x21860, 0x876321),
  (false, 0x17000017, 0x21860, 0x876324),
  (false, 0x17000017, 0x21860, 0x8763241),
  (false, 0x2, 0x21860, 0x8743261)
]

def packetGroup_35 : List GatePacket := [
  (false, 0x2082097, 0x21860, 0x874321),
  (false, 0x2082097, 0x21860, 0x8743261),
  (false, 0x4, 0x21860, 0x8643271),
  (false, 0x4104117, 0x21860, 0x864327)
]

def packetGroup_36 : List GatePacket := [
  (false, 0x4104117, 0x21860, 0x8643271),
  (false, 0x10, 0x21860, 0x7643281),
  (false, 0x20825c2, 0x21860, 0x874316),
  (false, 0x20825c2, 0x21860, 0x8743162)
]

def packetGroup_37 : List GatePacket := [
  (false, 0x175c0000, 0x21860, 0x876213),
  (false, 0x175c0000, 0x21860, 0x876214),
  (false, 0x175c0000, 0x21860, 0x8762143),
  (false, 0x80000, 0x21860, 0x8742163)
]

def packetGroup_38 : List GatePacket := [
  (false, 0x25c2082, 0x21860, 0x87421),
  (false, 0x25c2082, 0x21860, 0x874213),
  (false, 0x25c2082, 0x21860, 0x874216),
  (false, 0x25c2082, 0x21860, 0x8742163)
]

def packetGroup_39 : List GatePacket := [
  (false, 0x100000, 0x21860, 0x864217),
  (false, 0x100000, 0x21860, 0x8642173),
  (false, 0x45c4104, 0x21860, 0x8642173),
  (false, 0x2000000, 0x21860, 0x8732164)
]

def packetGroup_40 : List GatePacket := [
  (false, 0x17082082, 0x21860, 0x8732164),
  (false, 0x4000000, 0x20860, 0x8632174),
  (false, 0x17104104, 0x21860, 0x8632174),
  (false, 0x6186186, 0x21860, 0x843216)
]

def packetGroup_41 : List GatePacket := [
  (false, 0x6186186, 0x21860, 0x843217),
  (false, 0x6186186, 0x21860, 0x8432176),
  (false, 0x12492492, 0x21860, 0x743216),
  (false, 0x12492492, 0x21860, 0x743218)
]

def packetGroup_42 : List GatePacket := [
  (false, 0x12492492, 0x21860, 0x7432186),
  (true, 0x175d7017, 0x21860, 0x876431),
  (true, 0x175d7017, 0x21860, 0x8764312),
  (true, 0x170175d7, 0x21860, 0x876421)
]

def packetGroup_43 : List GatePacket := [
  (true, 0x170175d7, 0x21860, 0x8764213),
  (true, 0x5d75d7, 0x21860, 0x876321),
  (true, 0x5d75d7, 0x21860, 0x8763214),
  (true, 0x134d34d3, 0x21860, 0x864321)
]

def packetGroup_44 : List GatePacket := [
  (true, 0x134d34d3, 0x21860, 0x8643217),
  (true, 0x71c71c7, 0x21860, 0x764321),
  (true, 0x71c71c7, 0x21860, 0x7643218),
  (false, 0x5d7, 0x21860, 0x8765431)
]

def packetGroup_45 : List GatePacket := [
  (false, 0x5d7, 0x21860, 0x8765432),
  (false, 0x5d7, 0x21860, 0x87654321),
  (false, 0x5c0017, 0x21860, 0x8765421),
  (false, 0x5c0017, 0x21860, 0x8765423)
]

def packetGroup_46 : List GatePacket := [
  (false, 0x5c0017, 0x21860, 0x87654231),
  (false, 0x17000017, 0x21860, 0x8765321),
  (false, 0x17000017, 0x21860, 0x8765324),
  (false, 0x17000017, 0x21860, 0x87653241)
]

def packetGroup_47 : List GatePacket := [
  (false, 0x1, 0x21820, 0x8764321),
  (false, 0x1, 0x21820, 0x87643251),
  (false, 0x1041057, 0x21860, 0x8764321),
  (false, 0x1041057, 0x21860, 0x87643251)
]

def packetGroup_48 : List GatePacket := [
  (false, 0x2, 0x21860, 0x8754321),
  (false, 0x2, 0x21860, 0x87543261),
  (false, 0x2082097, 0x21860, 0x8754321),
  (false, 0x2082097, 0x21860, 0x87543261)
]

def packetGroup_49 : List GatePacket := [
  (false, 0x4, 0x21860, 0x8654321),
  (false, 0x4, 0x21860, 0x86543271),
  (false, 0x4104117, 0x21860, 0x865432),
  (false, 0x4104117, 0x21860, 0x8654321)
]

def packetGroup_50 : List GatePacket := [
  (false, 0x4104117, 0x21860, 0x8654327),
  (false, 0x4104117, 0x21860, 0x86543271),
  (false, 0x10, 0x21860, 0x7654321),
  (false, 0x10, 0x21860, 0x76543281)
]

def packetGroup_51 : List GatePacket := [
  (false, 0x20825c2, 0x21860, 0x875431),
  (false, 0x20825c2, 0x21860, 0x8754312),
  (false, 0x20825c2, 0x21860, 0x8754316),
  (false, 0x20825c2, 0x21860, 0x87543162)
]

def packetGroup_52 : List GatePacket := [
  (false, 0x175c0000, 0x21860, 0x8765213),
  (false, 0x175c0000, 0x21860, 0x8765214),
  (false, 0x175c0000, 0x21860, 0x87652143),
  (false, 0x40000, 0x20820, 0x8764213)
]

def packetGroup_53 : List GatePacket := [
  (false, 0x40000, 0x20820, 0x87642153),
  (false, 0x15c1041, 0x21860, 0x876421),
  (false, 0x15c1041, 0x21860, 0x8764213),
  (false, 0x15c1041, 0x21860, 0x8764215)
]

def packetGroup_54 : List GatePacket := [
  (false, 0x15c1041, 0x21860, 0x87642153),
  (false, 0x80000, 0x21860, 0x8754213),
  (false, 0x80000, 0x21860, 0x87542163),
  (false, 0x25c2082, 0x21860, 0x875421)
]

def packetGroup_55 : List GatePacket := [
  (false, 0x25c2082, 0x21860, 0x8754213),
  (false, 0x25c2082, 0x21860, 0x8754216),
  (false, 0x25c2082, 0x21860, 0x87542163),
  (false, 0x100000, 0x21860, 0x865421)
]

def packetGroup_56 : List GatePacket := [
  (false, 0x100000, 0x21860, 0x8654213),
  (false, 0x100000, 0x21860, 0x8654217),
  (false, 0x100000, 0x21860, 0x86542173),
  (false, 0x45c4104, 0x21860, 0x8654213)
]

def packetGroup_57 : List GatePacket := [
  (false, 0x45c4104, 0x21860, 0x86542173),
  (false, 0x1000000, 0x21860, 0x8763214),
  (false, 0x1000000, 0x21860, 0x87632154),
  (false, 0x17041041, 0x21860, 0x876321)
]

def packetGroup_58 : List GatePacket := [
  (false, 0x17041041, 0x21860, 0x8763214),
  (false, 0x17041041, 0x21860, 0x8763215),
  (false, 0x17041041, 0x21860, 0x87632154),
  (false, 0x2000000, 0x21860, 0x8753214)
]

def packetGroup_59 : List GatePacket := [
  (false, 0x2000000, 0x21860, 0x87532164),
  (false, 0x17082082, 0x21860, 0x8753214),
  (false, 0x17082082, 0x21860, 0x87532164),
  (false, 0x4000000, 0x20860, 0x8653214)
]

def packetGroup_60 : List GatePacket := [
  (false, 0x4000000, 0x20860, 0x86532174),
  (false, 0x17104104, 0x21860, 0x8653214),
  (false, 0x17104104, 0x21860, 0x86532174),
  (false, 0x30c30c3, 0x21860, 0x8743215)
]

def packetGroup_61 : List GatePacket := [
  (false, 0x30c30c3, 0x21860, 0x8743216),
  (false, 0x30c30c3, 0x21860, 0x87432165),
  (false, 0x5145145, 0x21860, 0x8643215),
  (false, 0x5145145, 0x21860, 0x8643217)
]

def packetGroup_62 : List GatePacket := [
  (false, 0x5145145, 0x21860, 0x86432175),
  (false, 0x6186186, 0x21860, 0x8543216),
  (false, 0x6186186, 0x21860, 0x8543217),
  (false, 0x6186186, 0x21860, 0x85432176)
]

def packetGroup_63 : List GatePacket := [
  (false, 0x12492492, 0x21860, 0x7543216),
  (false, 0x12492492, 0x21860, 0x7543218),
  (false, 0x12492492, 0x21860, 0x75432186),
  (true, 0x175d7017, 0x21860, 0x8765431)
]

def packetGroup_64 : List GatePacket := [
  (true, 0x175d7017, 0x21860, 0x87654312),
  (true, 0x170175d7, 0x21860, 0x8765421),
  (true, 0x170175d7, 0x21860, 0x87654213),
  (true, 0x5d75d7, 0x21860, 0x8765321)
]

def packetGroup_65 : List GatePacket := [
  (true, 0x5d75d7, 0x21860, 0x87653214),
  (true, 0x16596596, 0x21860, 0x8764321),
  (true, 0x16596596, 0x21860, 0x87643215),
  (true, 0x134d34d3, 0x21860, 0x8654321)
]

def packetGroup_66 : List GatePacket := [
  (true, 0x134d34d3, 0x21860, 0x86543217),
  (true, 0x71c71c7, 0x21860, 0x7654321),
  (true, 0x71c71c7, 0x21860, 0x76543218)
]

def packetGroups : List (List GatePacket) := [packetGroup_0, packetGroup_1, packetGroup_2, packetGroup_3, packetGroup_4, packetGroup_5, packetGroup_6, packetGroup_7, packetGroup_8, packetGroup_9, packetGroup_10, packetGroup_11, packetGroup_12, packetGroup_13, packetGroup_14, packetGroup_15, packetGroup_16, packetGroup_17, packetGroup_18, packetGroup_19, packetGroup_20, packetGroup_21, packetGroup_22, packetGroup_23, packetGroup_24, packetGroup_25, packetGroup_26, packetGroup_27, packetGroup_28, packetGroup_29, packetGroup_30, packetGroup_31, packetGroup_32, packetGroup_33, packetGroup_34, packetGroup_35, packetGroup_36, packetGroup_37, packetGroup_38, packetGroup_39, packetGroup_40, packetGroup_41, packetGroup_42, packetGroup_43, packetGroup_44, packetGroup_45, packetGroup_46, packetGroup_47, packetGroup_48, packetGroup_49, packetGroup_50, packetGroup_51, packetGroup_52, packetGroup_53, packetGroup_54, packetGroup_55, packetGroup_56, packetGroup_57, packetGroup_58, packetGroup_59, packetGroup_60, packetGroup_61, packetGroup_62, packetGroup_63, packetGroup_64, packetGroup_65, packetGroup_66]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem enumerate_exactly : packetGroups.flatten.map unpacked = first := by decide +kernel

theorem assemble (all : packetGroups.all (fun group => group.all (batchCompute 9)) = true) :
    roots.all refinedResult = true := by
  apply expandRefined permutations roles lanes cell target neg pairBits guard 7 roots labelCheck
  change first.all (fun c => !fastRefined roles lanes cell target neg pairBits guard 9 c.1 c.2) = true
  rw [← enumerate_exactly]
  apply List.all_eq_true.mpr
  intro s hm
  obtain ⟨packet, item, rfl⟩ := List.mem_map.mp hm
  obtain ⟨group, choice, element⟩ := List.mem_flatten.mp item
  rw [← constants_checked]
  exact List.all_eq_true.mp (List.all_eq_true.mp all group choice) packet element

end PEqualNP.Lease125030FastLower.Diagonal11
