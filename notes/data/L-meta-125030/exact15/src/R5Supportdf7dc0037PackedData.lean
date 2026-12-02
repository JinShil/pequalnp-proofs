import R5Supportdf7dc0037Data
import PackedFront
import RefinedRoot

namespace PEqualNP.Lease125030FastLower.R5Supportdf7dc0037
open PEqualNP.Lease125030FastLower
def frozenInputs : List Nat := [0x37, 0xdc0000, 0x37000000, 0x41040001, 0x82080002, 0x104100004, 0x410400010, 0x820800020]
def frozenBanks : List (Nat × List Nat) := [
  
]

def unpacked (input : GatePacket) : Bool × St :=
  decodePacket R5Supportdf7dc0037_inputs cell target lanes input

abbrev batchCompute (k : Nat) (p : GatePacket) : Bool :=
  let s := unpacked p
  !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard k s.1 s.2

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
  prove_submat_refined R5Supportdf7dc0037_valid validCuts legalSymmetries checked

def packetGroup_0 : List GatePacket := [
  (false, 0xdc0037, 0x0, 0x765431),
  (false, 0xdc0037, 0x0, 0x765432),
  (false, 0xdc0037, 0x0, 0x7654321),
  (false, 0x37000037, 0x0, 0x765421)
]

def packetGroup_1 : List GatePacket := [
  (false, 0x37000037, 0x0, 0x765423),
  (false, 0x37000037, 0x0, 0x7654231),
  (false, 0x1, 0x0, 0x7653241),
  (false, 0x41040037, 0x0, 0x765324)
]

def packetGroup_2 : List GatePacket := [
  (false, 0x41040037, 0x0, 0x7653241),
  (false, 0x2, 0x0, 0x7643251),
  (false, 0x82080037, 0x0, 0x7643251),
  (false, 0x4, 0x0, 0x7543261)
]

def packetGroup_3 : List GatePacket := [
  (false, 0x104100037, 0x0, 0x754321),
  (false, 0x104100037, 0x0, 0x7543261),
  (false, 0x10, 0x0, 0x6543271),
  (false, 0x410400037, 0x0, 0x65432)
]

def packetGroup_4 : List GatePacket := [
  (false, 0x410400037, 0x0, 0x654321),
  (false, 0x410400037, 0x0, 0x654327),
  (false, 0x410400037, 0x0, 0x6543271),
  (false, 0x37dc0000, 0x0, 0x765412)
]

def packetGroup_5 : List GatePacket := [
  (false, 0x37dc0000, 0x0, 0x765413),
  (false, 0x37dc0000, 0x0, 0x7654132),
  (false, 0x40000, 0x0, 0x7653142),
  (false, 0x41dc0001, 0x0, 0x765312)
]

def packetGroup_6 : List GatePacket := [
  (false, 0x41dc0001, 0x0, 0x7653142),
  (false, 0x80000, 0x0, 0x7643152),
  (false, 0x82dc0002, 0x0, 0x76431),
  (false, 0x82dc0002, 0x0, 0x764312)
]

def packetGroup_7 : List GatePacket := [
  (false, 0x82dc0002, 0x0, 0x764315),
  (false, 0x82dc0002, 0x0, 0x7643152),
  (false, 0x100000, 0x0, 0x754312),
  (false, 0x100000, 0x0, 0x7543162)
]

def packetGroup_8 : List GatePacket := [
  (false, 0x104dc0004, 0x0, 0x754316),
  (false, 0x104dc0004, 0x0, 0x7543162),
  (false, 0x400000, 0x0, 0x6543172),
  (false, 0x410dc0010, 0x0, 0x65431)
]

def packetGroup_9 : List GatePacket := [
  (false, 0x410dc0010, 0x0, 0x654312),
  (false, 0x410dc0010, 0x0, 0x654317),
  (false, 0x410dc0010, 0x0, 0x6543172),
  (false, 0x1000000, 0x0, 0x7652143)
]

def packetGroup_10 : List GatePacket := [
  (false, 0x77040001, 0x0, 0x7652143),
  (false, 0x2000000, 0x0, 0x7642153),
  (false, 0xb7080002, 0x0, 0x764213),
  (false, 0xb7080002, 0x0, 0x7642153)
]

def packetGroup_11 : List GatePacket := [
  (false, 0x4000000, 0x0, 0x7542163),
  (false, 0x137100004, 0x0, 0x75421),
  (false, 0x137100004, 0x0, 0x754213),
  (false, 0x137100004, 0x0, 0x754216)
]

def packetGroup_12 : List GatePacket := [
  (false, 0x137100004, 0x0, 0x7542163),
  (false, 0x10000000, 0x0, 0x6542173),
  (false, 0x437400010, 0x0, 0x654213),
  (false, 0x437400010, 0x0, 0x6542173)
]

def packetGroup_13 : List GatePacket := [
  (false, 0xc30c0003, 0x0, 0x763214),
  (false, 0xc30c0003, 0x0, 0x763215),
  (false, 0xc30c0003, 0x0, 0x7632154),
  (false, 0x145140005, 0x0, 0x753214)
]

def packetGroup_14 : List GatePacket := [
  (false, 0x145140005, 0x0, 0x753216),
  (false, 0x145140005, 0x0, 0x7532164),
  (false, 0x451440011, 0x0, 0x653214),
  (false, 0x451440011, 0x0, 0x653217)
]

def packetGroup_15 : List GatePacket := [
  (false, 0x451440011, 0x0, 0x6532174),
  (false, 0x186180006, 0x0, 0x743215),
  (false, 0x186180006, 0x0, 0x743216),
  (false, 0x186180006, 0x0, 0x7432165)
]

def packetGroup_16 : List GatePacket := [
  (false, 0x492480012, 0x0, 0x643215),
  (false, 0x492480012, 0x0, 0x643217),
  (false, 0x492480012, 0x0, 0x6432175),
  (false, 0x514500014, 0x0, 0x543216)
]

def packetGroup_17 : List GatePacket := [
  (false, 0x514500014, 0x0, 0x543217),
  (false, 0x514500014, 0x0, 0x5432176),
  (true, 0xdf7dc0000, 0x0, 0x765432),
  (true, 0xdf7dc0000, 0x0, 0x7654321)
]

def packetGroup_18 : List GatePacket := [
  (true, 0xdf7000037, 0x0, 0x765431),
  (true, 0xdf7000037, 0x0, 0x7654312),
  (true, 0xdc0dc0037, 0x0, 0x765421),
  (true, 0xdc0dc0037, 0x0, 0x7654213)
]

def packetGroup_19 : List GatePacket := [
  (true, 0xdb6d80036, 0x0, 0x765321),
  (true, 0xdb6d80036, 0x0, 0x7653214),
  (true, 0xd75d40035, 0x0, 0x764321),
  (true, 0xd75d40035, 0x0, 0x7643215)
]

def packetGroup_20 : List GatePacket := [
  (true, 0xcf3cc0033, 0x0, 0x754321),
  (true, 0xcf3cc0033, 0x0, 0x7543216),
  (true, 0x9e79c0027, 0x0, 0x654321),
  (true, 0x9e79c0027, 0x0, 0x6543217)
]

def packetGroup_21 : List GatePacket := [
  (false, 0xdc0037, 0x0, 0x865431),
  (false, 0xdc0037, 0x0, 0x865432),
  (false, 0xdc0037, 0x0, 0x8654321),
  (false, 0x37000037, 0x0, 0x865421)
]

def packetGroup_22 : List GatePacket := [
  (false, 0x37000037, 0x0, 0x865423),
  (false, 0x37000037, 0x0, 0x8654231),
  (false, 0x1, 0x0, 0x8653241),
  (false, 0x41040037, 0x0, 0x865324)
]

def packetGroup_23 : List GatePacket := [
  (false, 0x41040037, 0x0, 0x8653241),
  (false, 0x2, 0x0, 0x864321),
  (false, 0x2, 0x0, 0x8643251),
  (false, 0x82080037, 0x0, 0x8643251)
]

def packetGroup_24 : List GatePacket := [
  (false, 0x4, 0x0, 0x8543261),
  (false, 0x104100037, 0x0, 0x854321),
  (false, 0x104100037, 0x0, 0x8543261),
  (false, 0x20, 0x0, 0x6543281)
]

def packetGroup_25 : List GatePacket := [
  (false, 0x820800037, 0x0, 0x654321),
  (false, 0x820800037, 0x0, 0x6543281),
  (false, 0x37dc0000, 0x0, 0x865412),
  (false, 0x37dc0000, 0x0, 0x865413)
]

def packetGroup_26 : List GatePacket := [
  (false, 0x37dc0000, 0x0, 0x8654132),
  (false, 0x40000, 0x0, 0x8653142),
  (false, 0x41dc0001, 0x0, 0x865312),
  (false, 0x41dc0001, 0x0, 0x8653142)
]

def packetGroup_27 : List GatePacket := [
  (false, 0x80000, 0x0, 0x8643152),
  (false, 0x82dc0002, 0x0, 0x86431),
  (false, 0x82dc0002, 0x0, 0x864312),
  (false, 0x82dc0002, 0x0, 0x864315)
]

def packetGroup_28 : List GatePacket := [
  (false, 0x82dc0002, 0x0, 0x8643152),
  (false, 0x100000, 0x0, 0x8543162),
  (false, 0x104dc0004, 0x0, 0x854316),
  (false, 0x104dc0004, 0x0, 0x8543162)
]

def packetGroup_29 : List GatePacket := [
  (false, 0x800000, 0x0, 0x6543182),
  (false, 0x820dc0020, 0x0, 0x654312),
  (false, 0x820dc0020, 0x0, 0x6543182),
  (false, 0x1000000, 0x0, 0x8652143)
]

def packetGroup_30 : List GatePacket := [
  (false, 0x77040001, 0x0, 0x8652143),
  (false, 0x2000000, 0x0, 0x8642153),
  (false, 0xb7080002, 0x0, 0x864213),
  (false, 0xb7080002, 0x0, 0x8642153)
]

def packetGroup_31 : List GatePacket := [
  (false, 0x4000000, 0x0, 0x8542163),
  (false, 0x137100004, 0x0, 0x85421),
  (false, 0x137100004, 0x0, 0x854213),
  (false, 0x137100004, 0x0, 0x854216)
]

def packetGroup_32 : List GatePacket := [
  (false, 0x137100004, 0x0, 0x8542163),
  (false, 0x20000000, 0x0, 0x6542183),
  (false, 0x837800020, 0x0, 0x65421),
  (false, 0x837800020, 0x0, 0x654213)
]

def packetGroup_33 : List GatePacket := [
  (false, 0x837800020, 0x0, 0x654218),
  (false, 0x837800020, 0x0, 0x6542183),
  (false, 0xc30c0003, 0x0, 0x863214),
  (false, 0xc30c0003, 0x0, 0x863215)
]

def packetGroup_34 : List GatePacket := [
  (false, 0xc30c0003, 0x0, 0x8632154),
  (false, 0x145140005, 0x0, 0x853214),
  (false, 0x145140005, 0x0, 0x853216),
  (false, 0x145140005, 0x0, 0x8532164)
]

def packetGroup_35 : List GatePacket := [
  (false, 0x861840021, 0x0, 0x653214),
  (false, 0x861840021, 0x0, 0x653218),
  (false, 0x861840021, 0x0, 0x6532184),
  (false, 0x186180006, 0x0, 0x843215)
]

def packetGroup_36 : List GatePacket := [
  (false, 0x186180006, 0x0, 0x843216),
  (false, 0x186180006, 0x0, 0x8432165),
  (false, 0x8a2880022, 0x0, 0x643215),
  (false, 0x8a2880022, 0x0, 0x643218)
]

def packetGroup_37 : List GatePacket := [
  (false, 0x8a2880022, 0x0, 0x6432185),
  (false, 0x924900024, 0x0, 0x543216),
  (false, 0x924900024, 0x0, 0x543218),
  (false, 0x924900024, 0x0, 0x5432186)
]

def packetGroup_38 : List GatePacket := [
  (true, 0xdf7dc0000, 0x0, 0x865432),
  (true, 0xdf7dc0000, 0x0, 0x8654321),
  (true, 0xdf7000037, 0x0, 0x865431),
  (true, 0xdf7000037, 0x0, 0x8654312)
]

def packetGroup_39 : List GatePacket := [
  (true, 0xdc0dc0037, 0x0, 0x865421),
  (true, 0xdc0dc0037, 0x0, 0x8654213),
  (true, 0xdb6d80036, 0x0, 0x865321),
  (true, 0xdb6d80036, 0x0, 0x8653214)
]

def packetGroup_40 : List GatePacket := [
  (true, 0xd75d40035, 0x0, 0x864321),
  (true, 0xd75d40035, 0x0, 0x8643215),
  (true, 0xcf3cc0033, 0x0, 0x854321),
  (true, 0xcf3cc0033, 0x0, 0x8543216)
]

def packetGroup_41 : List GatePacket := [
  (true, 0x5d75c0017, 0x0, 0x654321),
  (true, 0x5d75c0017, 0x0, 0x6543218),
  (false, 0xdc0037, 0x0, 0x875431),
  (false, 0xdc0037, 0x0, 0x875432)
]

def packetGroup_42 : List GatePacket := [
  (false, 0xdc0037, 0x0, 0x8754321),
  (false, 0x37000037, 0x0, 0x875421),
  (false, 0x37000037, 0x0, 0x875423),
  (false, 0x37000037, 0x0, 0x8754231)
]

def packetGroup_43 : List GatePacket := [
  (false, 0x1, 0x0, 0x8753241),
  (false, 0x41040037, 0x0, 0x875324),
  (false, 0x41040037, 0x0, 0x8753241),
  (false, 0x2, 0x0, 0x8743251)
]

def packetGroup_44 : List GatePacket := [
  (false, 0x82080037, 0x0, 0x8743251),
  (false, 0x10, 0x0, 0x8543271),
  (false, 0x410400037, 0x0, 0x85432),
  (false, 0x410400037, 0x0, 0x854321)
]

def packetGroup_45 : List GatePacket := [
  (false, 0x410400037, 0x0, 0x854327),
  (false, 0x410400037, 0x0, 0x8543271),
  (false, 0x20, 0x0, 0x7543281),
  (false, 0x820800037, 0x0, 0x754321)
]

def packetGroup_46 : List GatePacket := [
  (false, 0x820800037, 0x0, 0x7543281),
  (false, 0x37dc0000, 0x0, 0x875412),
  (false, 0x37dc0000, 0x0, 0x875413),
  (false, 0x37dc0000, 0x0, 0x8754132)
]

def packetGroup_47 : List GatePacket := [
  (false, 0x40000, 0x0, 0x8753142),
  (false, 0x41dc0001, 0x0, 0x8753142),
  (false, 0x80000, 0x0, 0x8743152),
  (false, 0x82dc0002, 0x0, 0x874315)
]

def packetGroup_48 : List GatePacket := [
  (false, 0x82dc0002, 0x0, 0x8743152),
  (false, 0x400000, 0x0, 0x8543172),
  (false, 0x410dc0010, 0x0, 0x854317),
  (false, 0x410dc0010, 0x0, 0x8543172)
]

def packetGroup_49 : List GatePacket := [
  (false, 0x800000, 0x0, 0x754312),
  (false, 0x800000, 0x0, 0x7543182),
  (false, 0x820dc0020, 0x0, 0x7543182),
  (false, 0x1000000, 0x0, 0x8752143)
]

def packetGroup_50 : List GatePacket := [
  (false, 0x77040001, 0x0, 0x8752143),
  (false, 0x2000000, 0x0, 0x8742153),
  (false, 0xb7080002, 0x0, 0x874213),
  (false, 0xb7080002, 0x0, 0x8742153)
]

def packetGroup_51 : List GatePacket := [
  (false, 0x10000000, 0x0, 0x8542173),
  (false, 0x437400010, 0x0, 0x854213),
  (false, 0x437400010, 0x0, 0x8542173),
  (false, 0x20000000, 0x0, 0x7542183)
]

def packetGroup_52 : List GatePacket := [
  (false, 0x837800020, 0x0, 0x75421),
  (false, 0x837800020, 0x0, 0x754213),
  (false, 0x837800020, 0x0, 0x754218),
  (false, 0x837800020, 0x0, 0x7542183)
]

def packetGroup_53 : List GatePacket := [
  (false, 0xc30c0003, 0x0, 0x873214),
  (false, 0xc30c0003, 0x0, 0x873215),
  (false, 0xc30c0003, 0x0, 0x8732154),
  (false, 0x451440011, 0x0, 0x853214)
]

def packetGroup_54 : List GatePacket := [
  (false, 0x451440011, 0x0, 0x853217),
  (false, 0x451440011, 0x0, 0x8532174),
  (false, 0x861840021, 0x0, 0x753214),
  (false, 0x861840021, 0x0, 0x753218)
]

def packetGroup_55 : List GatePacket := [
  (false, 0x861840021, 0x0, 0x7532184),
  (false, 0x492480012, 0x0, 0x843215),
  (false, 0x492480012, 0x0, 0x843217),
  (false, 0x492480012, 0x0, 0x8432175)
]

def packetGroup_56 : List GatePacket := [
  (false, 0x8a2880022, 0x0, 0x743215),
  (false, 0x8a2880022, 0x0, 0x743218),
  (false, 0x8a2880022, 0x0, 0x7432185),
  (false, 0xc30c00030, 0x0, 0x543217)
]

def packetGroup_57 : List GatePacket := [
  (false, 0xc30c00030, 0x0, 0x543218),
  (false, 0xc30c00030, 0x0, 0x5432187),
  (true, 0xdf7dc0000, 0x0, 0x875432),
  (true, 0xdf7dc0000, 0x0, 0x8754321)
]

def packetGroup_58 : List GatePacket := [
  (true, 0xdf7000037, 0x0, 0x875431),
  (true, 0xdf7000037, 0x0, 0x8754312),
  (true, 0xdc0dc0037, 0x0, 0x875421),
  (true, 0xdc0dc0037, 0x0, 0x8754213)
]

def packetGroup_59 : List GatePacket := [
  (true, 0xdb6d80036, 0x0, 0x875321),
  (true, 0xdb6d80036, 0x0, 0x8753214),
  (true, 0xd75d40035, 0x0, 0x874321),
  (true, 0xd75d40035, 0x0, 0x8743215)
]

def packetGroup_60 : List GatePacket := [
  (true, 0x9e79c0027, 0x0, 0x854321),
  (true, 0x9e79c0027, 0x0, 0x8543217),
  (true, 0x5d75c0017, 0x0, 0x754321),
  (true, 0x5d75c0017, 0x0, 0x7543218)
]

def packetGroup_61 : List GatePacket := [
  (false, 0xdc0037, 0x0, 0x876431),
  (false, 0xdc0037, 0x0, 0x876432),
  (false, 0xdc0037, 0x0, 0x8764321),
  (false, 0x37000037, 0x0, 0x876421)
]

def packetGroup_62 : List GatePacket := [
  (false, 0x37000037, 0x0, 0x876423),
  (false, 0x37000037, 0x0, 0x8764231),
  (false, 0x1, 0x0, 0x8763241),
  (false, 0x41040037, 0x0, 0x87632)
]

def packetGroup_63 : List GatePacket := [
  (false, 0x41040037, 0x0, 0x876321),
  (false, 0x41040037, 0x0, 0x876324),
  (false, 0x41040037, 0x0, 0x8763241),
  (false, 0x4, 0x0, 0x8743261)
]

def packetGroup_64 : List GatePacket := [
  (false, 0x104100037, 0x0, 0x8743261),
  (false, 0x10, 0x0, 0x864321),
  (false, 0x10, 0x0, 0x8643271),
  (false, 0x410400037, 0x0, 0x864327)
]

def packetGroup_65 : List GatePacket := [
  (false, 0x410400037, 0x0, 0x8643271),
  (false, 0x20, 0x0, 0x7643281),
  (false, 0x820800037, 0x0, 0x7643281),
  (false, 0x37dc0000, 0x0, 0x876412)
]

def packetGroup_66 : List GatePacket := [
  (false, 0x37dc0000, 0x0, 0x876413),
  (false, 0x37dc0000, 0x0, 0x8764132),
  (false, 0x40000, 0x0, 0x8763142),
  (false, 0x41dc0001, 0x0, 0x876312)
]

def packetGroup_67 : List GatePacket := [
  (false, 0x41dc0001, 0x0, 0x8763142),
  (false, 0x100000, 0x0, 0x8743162),
  (false, 0x104dc0004, 0x0, 0x874316),
  (false, 0x104dc0004, 0x0, 0x8743162)
]

def packetGroup_68 : List GatePacket := [
  (false, 0x400000, 0x0, 0x8643172),
  (false, 0x410dc0010, 0x0, 0x86431),
  (false, 0x410dc0010, 0x0, 0x864312),
  (false, 0x410dc0010, 0x0, 0x864317)
]

def packetGroup_69 : List GatePacket := [
  (false, 0x410dc0010, 0x0, 0x8643172),
  (false, 0x800000, 0x0, 0x7643182),
  (false, 0x820dc0020, 0x0, 0x764312),
  (false, 0x820dc0020, 0x0, 0x7643182)
]

def packetGroup_70 : List GatePacket := [
  (false, 0x1000000, 0x0, 0x8762143),
  (false, 0x77040001, 0x0, 0x8762143),
  (false, 0x4000000, 0x0, 0x8742163),
  (false, 0x137100004, 0x0, 0x87421)
]

def packetGroup_71 : List GatePacket := [
  (false, 0x137100004, 0x0, 0x874213),
  (false, 0x137100004, 0x0, 0x874216),
  (false, 0x137100004, 0x0, 0x8742163),
  (false, 0x10000000, 0x0, 0x8642173)
]

def packetGroup_72 : List GatePacket := [
  (false, 0x437400010, 0x0, 0x864213),
  (false, 0x437400010, 0x0, 0x8642173),
  (false, 0x20000000, 0x0, 0x7642183),
  (false, 0x837800020, 0x0, 0x76421)
]

def packetGroup_73 : List GatePacket := [
  (false, 0x837800020, 0x0, 0x764213),
  (false, 0x837800020, 0x0, 0x764218),
  (false, 0x837800020, 0x0, 0x7642183),
  (false, 0x145140005, 0x0, 0x873214)
]

def packetGroup_74 : List GatePacket := [
  (false, 0x145140005, 0x0, 0x873216),
  (false, 0x145140005, 0x0, 0x8732164),
  (false, 0x451440011, 0x0, 0x863214),
  (false, 0x451440011, 0x0, 0x863217)
]

def packetGroup_75 : List GatePacket := [
  (false, 0x451440011, 0x0, 0x8632174),
  (false, 0x861840021, 0x0, 0x763214),
  (false, 0x861840021, 0x0, 0x763218),
  (false, 0x861840021, 0x0, 0x7632184)
]

def packetGroup_76 : List GatePacket := [
  (false, 0x514500014, 0x0, 0x843216),
  (false, 0x514500014, 0x0, 0x843217),
  (false, 0x514500014, 0x0, 0x8432176),
  (false, 0x924900024, 0x0, 0x743216)
]

def packetGroup_77 : List GatePacket := [
  (false, 0x924900024, 0x0, 0x743218),
  (false, 0x924900024, 0x0, 0x7432186),
  (false, 0xc30c00030, 0x0, 0x643217),
  (false, 0xc30c00030, 0x0, 0x643218)
]

def packetGroup_78 : List GatePacket := [
  (false, 0xc30c00030, 0x0, 0x6432187),
  (true, 0xdf7dc0000, 0x0, 0x876432),
  (true, 0xdf7dc0000, 0x0, 0x8764321),
  (true, 0xdf7000037, 0x0, 0x876431)
]

def packetGroup_79 : List GatePacket := [
  (true, 0xdf7000037, 0x0, 0x8764312),
  (true, 0xdc0dc0037, 0x0, 0x876421),
  (true, 0xdc0dc0037, 0x0, 0x8764213),
  (true, 0xdb6d80036, 0x0, 0x876321)
]

def packetGroup_80 : List GatePacket := [
  (true, 0xdb6d80036, 0x0, 0x8763214),
  (true, 0xcf3cc0033, 0x0, 0x874321),
  (true, 0xcf3cc0033, 0x0, 0x8743216),
  (true, 0x9e79c0027, 0x0, 0x864321)
]

def packetGroup_81 : List GatePacket := [
  (true, 0x9e79c0027, 0x0, 0x8643217),
  (true, 0x5d75c0017, 0x0, 0x764321),
  (true, 0x5d75c0017, 0x0, 0x7643218),
  (false, 0xdc0037, 0x0, 0x876531)
]

def packetGroup_82 : List GatePacket := [
  (false, 0xdc0037, 0x0, 0x876532),
  (false, 0xdc0037, 0x0, 0x8765321),
  (false, 0x37000037, 0x0, 0x876521),
  (false, 0x37000037, 0x0, 0x876523)
]

def packetGroup_83 : List GatePacket := [
  (false, 0x37000037, 0x0, 0x8765231),
  (false, 0x2, 0x0, 0x8763251),
  (false, 0x82080037, 0x0, 0x876321),
  (false, 0x82080037, 0x0, 0x8763251)
]

def packetGroup_84 : List GatePacket := [
  (false, 0x4, 0x0, 0x8753261),
  (false, 0x104100037, 0x0, 0x8753261),
  (false, 0x10, 0x0, 0x8653271),
  (false, 0x410400037, 0x0, 0x865327)
]

def packetGroup_85 : List GatePacket := [
  (false, 0x410400037, 0x0, 0x8653271),
  (false, 0x20, 0x0, 0x7653281),
  (false, 0x820800037, 0x0, 0x7653281),
  (false, 0x37dc0000, 0x0, 0x876512)
]

def packetGroup_86 : List GatePacket := [
  (false, 0x37dc0000, 0x0, 0x876513),
  (false, 0x37dc0000, 0x0, 0x8765132),
  (false, 0x80000, 0x0, 0x8763152),
  (false, 0x82dc0002, 0x0, 0x87631)
]

def packetGroup_87 : List GatePacket := [
  (false, 0x82dc0002, 0x0, 0x876312),
  (false, 0x82dc0002, 0x0, 0x876315),
  (false, 0x82dc0002, 0x0, 0x8763152),
  (false, 0x100000, 0x0, 0x8753162)
]

def packetGroup_88 : List GatePacket := [
  (false, 0x104dc0004, 0x0, 0x875316),
  (false, 0x104dc0004, 0x0, 0x8753162),
  (false, 0x400000, 0x0, 0x8653172),
  (false, 0x410dc0010, 0x0, 0x86531)
]

def packetGroup_89 : List GatePacket := [
  (false, 0x410dc0010, 0x0, 0x865312),
  (false, 0x410dc0010, 0x0, 0x865317),
  (false, 0x410dc0010, 0x0, 0x8653172),
  (false, 0x800000, 0x0, 0x7653182)
]

def packetGroup_90 : List GatePacket := [
  (false, 0x820dc0020, 0x0, 0x765312),
  (false, 0x820dc0020, 0x0, 0x7653182),
  (false, 0x2000000, 0x0, 0x8762153),
  (false, 0xb7080002, 0x0, 0x8762153)
]

def packetGroup_91 : List GatePacket := [
  (false, 0x4000000, 0x0, 0x8752163),
  (false, 0x137100004, 0x0, 0x875216),
  (false, 0x137100004, 0x0, 0x8752163),
  (false, 0x10000000, 0x0, 0x8652173)
]

def packetGroup_92 : List GatePacket := [
  (false, 0x437400010, 0x0, 0x8652173),
  (false, 0x20000000, 0x0, 0x7652183),
  (false, 0x837800020, 0x0, 0x765218),
  (false, 0x837800020, 0x0, 0x7652183)
]

def packetGroup_93 : List GatePacket := [
  (false, 0x186180006, 0x0, 0x873215),
  (false, 0x186180006, 0x0, 0x873216),
  (false, 0x186180006, 0x0, 0x8732165),
  (false, 0x492480012, 0x0, 0x863215)
]

def packetGroup_94 : List GatePacket := [
  (false, 0x492480012, 0x0, 0x863217),
  (false, 0x492480012, 0x0, 0x8632175),
  (false, 0x8a2880022, 0x0, 0x763215),
  (false, 0x8a2880022, 0x0, 0x763218)
]

def packetGroup_95 : List GatePacket := [
  (false, 0x8a2880022, 0x0, 0x7632185),
  (false, 0x514500014, 0x0, 0x853216),
  (false, 0x514500014, 0x0, 0x853217),
  (false, 0x514500014, 0x0, 0x8532176)
]

def packetGroup_96 : List GatePacket := [
  (false, 0x924900024, 0x0, 0x753216),
  (false, 0x924900024, 0x0, 0x753218),
  (false, 0x924900024, 0x0, 0x7532186),
  (false, 0xc30c00030, 0x0, 0x653217)
]

def packetGroup_97 : List GatePacket := [
  (false, 0xc30c00030, 0x0, 0x653218),
  (false, 0xc30c00030, 0x0, 0x6532187),
  (true, 0xdf7dc0000, 0x0, 0x876532),
  (true, 0xdf7dc0000, 0x0, 0x8765321)
]

def packetGroup_98 : List GatePacket := [
  (true, 0xdf7000037, 0x0, 0x876531),
  (true, 0xdf7000037, 0x0, 0x8765312),
  (true, 0xdc0dc0037, 0x0, 0x876521),
  (true, 0xdc0dc0037, 0x0, 0x8765213)
]

def packetGroup_99 : List GatePacket := [
  (true, 0xd75d40035, 0x0, 0x876321),
  (true, 0xd75d40035, 0x0, 0x8763215),
  (true, 0xcf3cc0033, 0x0, 0x875321),
  (true, 0xcf3cc0033, 0x0, 0x8753216)
]

def packetGroup_100 : List GatePacket := [
  (true, 0x9e79c0027, 0x0, 0x865321),
  (true, 0x9e79c0027, 0x0, 0x8653217),
  (true, 0x5d75c0017, 0x0, 0x765321),
  (true, 0x5d75c0017, 0x0, 0x7653218)
]

def packetGroup_101 : List GatePacket := [
  (false, 0xdc0037, 0x0, 0x8765431),
  (false, 0xdc0037, 0x0, 0x8765432),
  (false, 0x37000037, 0x0, 0x8765421),
  (false, 0x37000037, 0x0, 0x8765423)
]

def packetGroup_102 : List GatePacket := [
  (false, 0x37000037, 0x0, 0x87654231),
  (false, 0x1, 0x0, 0x8765321),
  (false, 0x41040037, 0x0, 0x876532),
  (false, 0x41040037, 0x0, 0x8765321)
]

def packetGroup_103 : List GatePacket := [
  (false, 0x41040037, 0x0, 0x8765324),
  (false, 0x2, 0x0, 0x8764321),
  (false, 0x82080037, 0x0, 0x8764321),
  (false, 0x4, 0x0, 0x8754321)
]

def packetGroup_104 : List GatePacket := [
  (false, 0x104100037, 0x0, 0x8754321),
  (false, 0x10, 0x0, 0x8654321),
  (false, 0x410400037, 0x0, 0x865432),
  (false, 0x410400037, 0x0, 0x8654321)
]

def packetGroup_105 : List GatePacket := [
  (false, 0x410400037, 0x0, 0x8654327),
  (false, 0x20, 0x0, 0x7654321),
  (false, 0x820800037, 0x0, 0x7654321),
  (false, 0x37dc0000, 0x0, 0x8765412)
]

def packetGroup_106 : List GatePacket := [
  (false, 0x37dc0000, 0x0, 0x8765413),
  (false, 0x40000, 0x0, 0x8765312),
  (false, 0x41dc0001, 0x0, 0x8765312),
  (false, 0x80000, 0x0, 0x8764312)
]

def packetGroup_107 : List GatePacket := [
  (false, 0x82dc0002, 0x0, 0x876431),
  (false, 0x82dc0002, 0x0, 0x8764312),
  (false, 0x82dc0002, 0x0, 0x8764315),
  (false, 0x100000, 0x0, 0x8754312)
]

def packetGroup_108 : List GatePacket := [
  (false, 0x104dc0004, 0x0, 0x875431),
  (false, 0x104dc0004, 0x0, 0x8754312),
  (false, 0x104dc0004, 0x0, 0x8754316),
  (false, 0x400000, 0x0, 0x8654312)
]

def packetGroup_109 : List GatePacket := [
  (false, 0x410dc0010, 0x0, 0x865431),
  (false, 0x410dc0010, 0x0, 0x8654312),
  (false, 0x410dc0010, 0x0, 0x8654317),
  (false, 0x800000, 0x0, 0x7654312)
]

def packetGroup_110 : List GatePacket := [
  (false, 0x820dc0020, 0x0, 0x7654312),
  (false, 0x1000000, 0x0, 0x8765213),
  (false, 0x77040001, 0x0, 0x8765213),
  (false, 0x2000000, 0x0, 0x8764213)
]

def packetGroup_111 : List GatePacket := [
  (false, 0xb7080002, 0x0, 0x8764213),
  (false, 0x4000000, 0x0, 0x8754213),
  (false, 0x137100004, 0x0, 0x875421),
  (false, 0x137100004, 0x0, 0x8754213)
]

def packetGroup_112 : List GatePacket := [
  (false, 0x137100004, 0x0, 0x8754216),
  (false, 0x10000000, 0x0, 0x8654213),
  (false, 0x437400010, 0x0, 0x8654213),
  (false, 0x20000000, 0x0, 0x7654213)
]

def packetGroup_113 : List GatePacket := [
  (false, 0x837800020, 0x0, 0x765421),
  (false, 0x837800020, 0x0, 0x7654213),
  (false, 0x837800020, 0x0, 0x7654218),
  (false, 0xc30c0003, 0x0, 0x8763214)
]

def packetGroup_114 : List GatePacket := [
  (false, 0xc30c0003, 0x0, 0x8763215),
  (false, 0x145140005, 0x0, 0x8753214),
  (false, 0x145140005, 0x0, 0x8753216),
  (false, 0x451440011, 0x0, 0x8653214)
]

def packetGroup_115 : List GatePacket := [
  (false, 0x451440011, 0x0, 0x8653217),
  (false, 0x861840021, 0x0, 0x7653214),
  (false, 0x861840021, 0x0, 0x7653218),
  (false, 0x186180006, 0x0, 0x8743215)
]

def packetGroup_116 : List GatePacket := [
  (false, 0x186180006, 0x0, 0x8743216),
  (false, 0x492480012, 0x0, 0x8643215),
  (false, 0x492480012, 0x0, 0x8643217),
  (false, 0x8a2880022, 0x0, 0x7643215)
]

def packetGroup_117 : List GatePacket := [
  (false, 0x8a2880022, 0x0, 0x7643218),
  (false, 0x514500014, 0x0, 0x8543216),
  (false, 0x514500014, 0x0, 0x8543217),
  (false, 0x924900024, 0x0, 0x7543216)
]

def packetGroup_118 : List GatePacket := [
  (false, 0x924900024, 0x0, 0x7543218),
  (false, 0xc30c00030, 0x0, 0x6543217),
  (false, 0xc30c00030, 0x0, 0x6543218),
  (true, 0xdf7dc0000, 0x0, 0x8765432)
]

def packetGroup_119 : List GatePacket := [
  (true, 0xdf7000037, 0x0, 0x8765431),
  (true, 0xdc0dc0037, 0x0, 0x8765421),
  (true, 0xdb6d80036, 0x0, 0x8765321),
  (true, 0xd75d40035, 0x0, 0x8764321)
]

def packetGroup_120 : List GatePacket := [
  (true, 0xcf3cc0033, 0x0, 0x8754321),
  (true, 0x9e79c0027, 0x0, 0x8654321),
  (true, 0x5d75c0017, 0x0, 0x7654321)
]

def packetGroups : List (List GatePacket) := [packetGroup_0, packetGroup_1, packetGroup_2, packetGroup_3, packetGroup_4, packetGroup_5, packetGroup_6, packetGroup_7, packetGroup_8, packetGroup_9, packetGroup_10, packetGroup_11, packetGroup_12, packetGroup_13, packetGroup_14, packetGroup_15, packetGroup_16, packetGroup_17, packetGroup_18, packetGroup_19, packetGroup_20, packetGroup_21, packetGroup_22, packetGroup_23, packetGroup_24, packetGroup_25, packetGroup_26, packetGroup_27, packetGroup_28, packetGroup_29, packetGroup_30, packetGroup_31, packetGroup_32, packetGroup_33, packetGroup_34, packetGroup_35, packetGroup_36, packetGroup_37, packetGroup_38, packetGroup_39, packetGroup_40, packetGroup_41, packetGroup_42, packetGroup_43, packetGroup_44, packetGroup_45, packetGroup_46, packetGroup_47, packetGroup_48, packetGroup_49, packetGroup_50, packetGroup_51, packetGroup_52, packetGroup_53, packetGroup_54, packetGroup_55, packetGroup_56, packetGroup_57, packetGroup_58, packetGroup_59, packetGroup_60, packetGroup_61, packetGroup_62, packetGroup_63, packetGroup_64, packetGroup_65, packetGroup_66, packetGroup_67, packetGroup_68, packetGroup_69, packetGroup_70, packetGroup_71, packetGroup_72, packetGroup_73, packetGroup_74, packetGroup_75, packetGroup_76, packetGroup_77, packetGroup_78, packetGroup_79, packetGroup_80, packetGroup_81, packetGroup_82, packetGroup_83, packetGroup_84, packetGroup_85, packetGroup_86, packetGroup_87, packetGroup_88, packetGroup_89, packetGroup_90, packetGroup_91, packetGroup_92, packetGroup_93, packetGroup_94, packetGroup_95, packetGroup_96, packetGroup_97, packetGroup_98, packetGroup_99, packetGroup_100, packetGroup_101, packetGroup_102, packetGroup_103, packetGroup_104, packetGroup_105, packetGroup_106, packetGroup_107, packetGroup_108, packetGroup_109, packetGroup_110, packetGroup_111, packetGroup_112, packetGroup_113, packetGroup_114, packetGroup_115, packetGroup_116, packetGroup_117, packetGroup_118, packetGroup_119, packetGroup_120]

def frame_0 : St := ⟨0, 0x0, decodeTail R5Supportdf7dc0037_inputs 16 0x7654321⟩
def window_0 : List GatePacket := (packetGroups.flatten.drop 0).take 84

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowExact_0 : window_0.map unpacked =
    symmetricOneKids permutations inputRoles lanes cell pairBits guard 9 frame_0 := by decide +kernel

def frame_1 : St := ⟨0, 0x0, decodeTail R5Supportdf7dc0037_inputs 16 0x8654321⟩
def window_1 : List GatePacket := (packetGroups.flatten.drop 84).take 82

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowExact_1 : window_1.map unpacked =
    symmetricOneKids permutations inputRoles lanes cell pairBits guard 9 frame_1 := by decide +kernel

def frame_2 : St := ⟨0, 0x0, decodeTail R5Supportdf7dc0037_inputs 16 0x8754321⟩
def window_2 : List GatePacket := (packetGroups.flatten.drop 166).take 78

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowExact_2 : window_2.map unpacked =
    symmetricOneKids permutations inputRoles lanes cell pairBits guard 9 frame_2 := by decide +kernel

def frame_3 : St := ⟨0, 0x0, decodeTail R5Supportdf7dc0037_inputs 16 0x8764321⟩
def window_3 : List GatePacket := (packetGroups.flatten.drop 244).take 83

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowExact_3 : window_3.map unpacked =
    symmetricOneKids permutations inputRoles lanes cell pairBits guard 9 frame_3 := by decide +kernel

def frame_4 : St := ⟨0, 0x0, decodeTail R5Supportdf7dc0037_inputs 16 0x8765321⟩
def window_4 : List GatePacket := (packetGroups.flatten.drop 327).take 77

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowExact_4 : window_4.map unpacked =
    symmetricOneKids permutations inputRoles lanes cell pairBits guard 9 frame_4 := by decide +kernel

def frame_5 : St := ⟨0, 0x0, decodeTail R5Supportdf7dc0037_inputs 16 0x87654321⟩
def window_5 : List GatePacket := (packetGroups.flatten.drop 404).take 79

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowExact_5 : window_5.map unpacked =
    symmetricOneKids permutations inputRoles lanes cell pairBits guard 9 frame_5 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootsVerified : roots = [frame_0, frame_1, frame_2, frame_3, frame_4, frame_5] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowsCover : packetGroups.flatten = ([window_0, window_1, window_2, window_3, window_4, window_5] : List (List GatePacket)).flatten :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem enumerate_exactly : packetGroups.flatten.map unpacked = first := by
  rw [windowsCover, List.map_flatten, first, rootsVerified]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.flatMap_cons, List.flatMap_nil,
    windowExact_0, windowExact_1, windowExact_2, windowExact_3, windowExact_4, windowExact_5]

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

end PEqualNP.Lease125030FastLower.R5Supportdf7dc0037
