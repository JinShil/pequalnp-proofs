import Diagonal10Data
import PackedFront
import RefinedRoot

namespace PEqualNP.Lease125030FastLower.Diagonal10
open PEqualNP.Lease125030FastLower
def frozenInputs : List Nat := [0x17, 0x5c0, 0x5c0000, 0x17000000, 0x1040041, 0x2080082, 0x4100104, 0x10400410]
def frozenBanks : List (Nat × List Nat) := [
  (0x135805d7, [0x17, 0x5c0, 0x580000, 0x13000000, 0x1000041, 0x2080082, 0x100104, 0x10400410]),
  (0x175805d6, [0x16, 0x5c0, 0x580000, 0x17000000, 0x1000040, 0x2080082, 0x4100104, 0x10400410])
]

def unpacked (input : GatePacket) : Bool × St :=
  decodePacket Diagonal10_inputs cell target lanes input

abbrev batchCompute (k : Nat) (p : GatePacket) : Bool :=
  let s := unpacked p
  !runRefined frozenInputs frozenBanks lanes 8 8 cell target neg pairBits guard k s.1 s.2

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
  prove_submat_refined Diagonal10_valid validCuts legalSymmetries checked

def packetGroup_0 : List GatePacket := [
  (false, 0x5d7, 0x820, 0x76531),
  (false, 0x5d7, 0x820, 0x76532),
  (false, 0x5d7, 0x820, 0x765321),
  (false, 0x5c0017, 0x820, 0x76521),
  (false, 0x5c0017, 0x820, 0x76523)
]

def packetGroup_1 : List GatePacket := [
  (false, 0x5c0017, 0x820, 0x765231),
  (false, 0x1040057, 0x820, 0x763251),
  (false, 0x2, 0x820, 0x753261),
  (false, 0x2080097, 0x820, 0x75326),
  (false, 0x2080097, 0x820, 0x753261)
]

def packetGroup_2 : List GatePacket := [
  (false, 0x4, 0x820, 0x653271),
  (false, 0x4100117, 0x820, 0x65321),
  (false, 0x4100117, 0x820, 0x653271),
  (false, 0x5c05c0, 0x820, 0x76512),
  (false, 0x5c05c0, 0x820, 0x76513)
]

def packetGroup_3 : List GatePacket := [
  (false, 0x5c05c0, 0x820, 0x765132),
  (false, 0x40, 0x820, 0x763152),
  (false, 0x10405c1, 0x820, 0x76312),
  (false, 0x10405c1, 0x820, 0x763152),
  (false, 0x80, 0x820, 0x753162)
]

def packetGroup_4 : List GatePacket := [
  (false, 0x20805c2, 0x820, 0x753162),
  (false, 0x100, 0x820, 0x653172),
  (false, 0x41005c4, 0x820, 0x653172),
  (false, 0x15c0041, 0x820, 0x7621),
  (false, 0x15c0041, 0x820, 0x76213)
]

def packetGroup_5 : List GatePacket := [
  (false, 0x15c0041, 0x820, 0x76215),
  (false, 0x15c0041, 0x820, 0x762153),
  (false, 0x80000, 0x820, 0x752163),
  (false, 0x25c0082, 0x820, 0x75213),
  (false, 0x25c0082, 0x820, 0x752163)
]

def packetGroup_6 : List GatePacket := [
  (false, 0x100000, 0x820, 0x652173),
  (false, 0x45c0104, 0x820, 0x65217),
  (false, 0x45c0104, 0x820, 0x652173),
  (false, 0x30c00c3, 0x820, 0x73215),
  (false, 0x30c00c3, 0x820, 0x73216)
]

def packetGroup_7 : List GatePacket := [
  (false, 0x30c00c3, 0x820, 0x732165),
  (false, 0x5140145, 0x820, 0x63215),
  (false, 0x5140145, 0x820, 0x63217),
  (false, 0x5140145, 0x820, 0x632175),
  (false, 0x6180186, 0x820, 0x53216)
]

def packetGroup_8 : List GatePacket := [
  (false, 0x6180186, 0x820, 0x53217),
  (false, 0x6180186, 0x820, 0x532176),
  (true, 0x175c05c0, 0x820, 0x76532),
  (true, 0x175c05c0, 0x820, 0x765321),
  (true, 0x175c0017, 0x820, 0x76531)
]

def packetGroup_9 : List GatePacket := [
  (true, 0x175c0017, 0x820, 0x765312),
  (true, 0x170005d7, 0x820, 0x76521),
  (true, 0x170005d7, 0x820, 0x765213),
  (true, 0x16580596, 0x820, 0x76321),
  (true, 0x16580596, 0x820, 0x763215)
]

def packetGroup_10 : List GatePacket := [
  (true, 0x15540555, 0x820, 0x75321),
  (true, 0x15540555, 0x820, 0x753216),
  (true, 0x134c04d3, 0x820, 0x65321),
  (true, 0x134c04d3, 0x820, 0x653217),
  (false, 0x5d7, 0x820, 0x76541)
]

def packetGroup_11 : List GatePacket := [
  (false, 0x5d7, 0x820, 0x76542),
  (false, 0x5d7, 0x820, 0x765421),
  (false, 0x17000017, 0x820, 0x76521),
  (false, 0x17000017, 0x820, 0x76524),
  (false, 0x17000017, 0x820, 0x765241)
]

def packetGroup_12 : List GatePacket := [
  (false, 0x1040057, 0x820, 0x764251),
  (false, 0x2, 0x820, 0x754261),
  (false, 0x2080097, 0x820, 0x754261),
  (false, 0x4, 0x820, 0x654271),
  (false, 0x4100117, 0x820, 0x65421)
]

def packetGroup_13 : List GatePacket := [
  (false, 0x4100117, 0x820, 0x654271),
  (false, 0x170005c0, 0x820, 0x76512),
  (false, 0x170005c0, 0x820, 0x76514),
  (false, 0x170005c0, 0x820, 0x765142),
  (false, 0x40, 0x820, 0x764152)
]

def packetGroup_14 : List GatePacket := [
  (false, 0x10405c1, 0x820, 0x76412),
  (false, 0x10405c1, 0x820, 0x764152),
  (false, 0x80, 0x820, 0x754162),
  (false, 0x20805c2, 0x820, 0x75416),
  (false, 0x20805c2, 0x820, 0x754162)
]

def packetGroup_15 : List GatePacket := [
  (false, 0x100, 0x820, 0x654172),
  (false, 0x41005c4, 0x820, 0x654172),
  (false, 0x1000000, 0x820, 0x762154),
  (false, 0x17040041, 0x820, 0x76215),
  (false, 0x17040041, 0x820, 0x762154)
]

def packetGroup_16 : List GatePacket := [
  (false, 0x2000000, 0x820, 0x752164),
  (false, 0x17080082, 0x820, 0x75214),
  (false, 0x17080082, 0x820, 0x752164),
  (false, 0x17100104, 0x820, 0x6521),
  (false, 0x17100104, 0x820, 0x65214)
]

def packetGroup_17 : List GatePacket := [
  (false, 0x17100104, 0x820, 0x65217),
  (false, 0x17100104, 0x820, 0x652174),
  (false, 0x30c00c3, 0x820, 0x74215),
  (false, 0x30c00c3, 0x820, 0x74216),
  (false, 0x30c00c3, 0x820, 0x742165)
]

def packetGroup_18 : List GatePacket := [
  (false, 0x5140145, 0x820, 0x64215),
  (false, 0x5140145, 0x820, 0x64217),
  (false, 0x5140145, 0x820, 0x642175),
  (false, 0x6180186, 0x820, 0x54216),
  (false, 0x6180186, 0x820, 0x54217)
]

def packetGroup_19 : List GatePacket := [
  (false, 0x6180186, 0x820, 0x542176),
  (true, 0x175c05c0, 0x820, 0x76542),
  (true, 0x175c05c0, 0x820, 0x765421),
  (true, 0x175c0017, 0x820, 0x76541),
  (true, 0x175c0017, 0x820, 0x765412)
]

def packetGroup_20 : List GatePacket := [
  (true, 0x5c05d7, 0x820, 0x76521),
  (true, 0x5c05d7, 0x820, 0x765214),
  (true, 0x16580596, 0x820, 0x76421),
  (true, 0x16580596, 0x820, 0x764215),
  (true, 0x15540555, 0x820, 0x75421)
]

def packetGroup_21 : List GatePacket := [
  (true, 0x15540555, 0x820, 0x754216),
  (true, 0x134c04d3, 0x820, 0x65421),
  (true, 0x134c04d3, 0x820, 0x654217),
  (false, 0x5c0017, 0x820, 0x76541),
  (false, 0x5c0017, 0x820, 0x76543)
]

def packetGroup_22 : List GatePacket := [
  (false, 0x5c0017, 0x820, 0x765431),
  (false, 0x17000017, 0x820, 0x76531),
  (false, 0x17000017, 0x820, 0x76534),
  (false, 0x17000017, 0x820, 0x765341),
  (false, 0x1040057, 0x820, 0x76435)
]

def packetGroup_23 : List GatePacket := [
  (false, 0x1040057, 0x820, 0x764351),
  (false, 0x2, 0x820, 0x754361),
  (false, 0x2080097, 0x820, 0x754361),
  (false, 0x4, 0x820, 0x654371),
  (false, 0x4100117, 0x820, 0x6543)
]

def packetGroup_24 : List GatePacket := [
  (false, 0x4100117, 0x820, 0x65431),
  (false, 0x4100117, 0x820, 0x65437),
  (false, 0x4100117, 0x820, 0x654371),
  (false, 0x175c0000, 0x820, 0x76513),
  (false, 0x175c0000, 0x820, 0x76514)
]

def packetGroup_25 : List GatePacket := [
  (false, 0x175c0000, 0x820, 0x765143),
  (false, 0x15c0041, 0x820, 0x76413),
  (false, 0x15c0041, 0x820, 0x764153),
  (false, 0x80000, 0x820, 0x754163),
  (false, 0x25c0082, 0x820, 0x7541)
]

def packetGroup_26 : List GatePacket := [
  (false, 0x25c0082, 0x820, 0x75413),
  (false, 0x25c0082, 0x820, 0x75416),
  (false, 0x25c0082, 0x820, 0x754163),
  (false, 0x100000, 0x820, 0x654173),
  (false, 0x45c0104, 0x820, 0x654173)
]

def packetGroup_27 : List GatePacket := [
  (false, 0x1000000, 0x820, 0x763154),
  (false, 0x17040041, 0x820, 0x763154),
  (false, 0x2000000, 0x820, 0x753164),
  (false, 0x17080082, 0x820, 0x75314),
  (false, 0x17080082, 0x820, 0x753164)
]

def packetGroup_28 : List GatePacket := [
  (false, 0x17100104, 0x820, 0x65314),
  (false, 0x17100104, 0x820, 0x653174),
  (false, 0x30c00c3, 0x820, 0x74315),
  (false, 0x30c00c3, 0x820, 0x74316),
  (false, 0x30c00c3, 0x820, 0x743165)
]

def packetGroup_29 : List GatePacket := [
  (false, 0x5140145, 0x820, 0x64315),
  (false, 0x5140145, 0x820, 0x64317),
  (false, 0x5140145, 0x820, 0x643175),
  (false, 0x6180186, 0x820, 0x54316),
  (false, 0x6180186, 0x820, 0x54317)
]

def packetGroup_30 : List GatePacket := [
  (false, 0x6180186, 0x820, 0x543176),
  (true, 0x175c05c0, 0x820, 0x76543),
  (true, 0x175c05c0, 0x820, 0x765431),
  (true, 0x170005d7, 0x820, 0x76541),
  (true, 0x170005d7, 0x820, 0x765413)
]

def packetGroup_31 : List GatePacket := [
  (true, 0x5c05d7, 0x820, 0x76531),
  (true, 0x5c05d7, 0x820, 0x765314),
  (true, 0x16580596, 0x820, 0x76431),
  (true, 0x16580596, 0x820, 0x764315),
  (true, 0x15540555, 0x820, 0x75431)
]

def packetGroup_32 : List GatePacket := [
  (true, 0x15540555, 0x820, 0x754316),
  (true, 0x134c04d3, 0x820, 0x65431),
  (true, 0x134c04d3, 0x820, 0x654317),
  (false, 0x5c05c0, 0x820, 0x76542),
  (false, 0x5c05c0, 0x820, 0x76543)
]

def packetGroup_33 : List GatePacket := [
  (false, 0x5c05c0, 0x820, 0x765432),
  (false, 0x170005c0, 0x820, 0x76532),
  (false, 0x170005c0, 0x820, 0x76534),
  (false, 0x170005c0, 0x820, 0x765342),
  (false, 0x40, 0x820, 0x764352)
]

def packetGroup_34 : List GatePacket := [
  (false, 0x10405c1, 0x820, 0x7643),
  (false, 0x10405c1, 0x820, 0x76432),
  (false, 0x10405c1, 0x820, 0x76435),
  (false, 0x10405c1, 0x820, 0x764352),
  (false, 0x80, 0x820, 0x754362)
]

def packetGroup_35 : List GatePacket := [
  (false, 0x20805c2, 0x820, 0x754362),
  (false, 0x100, 0x820, 0x654372),
  (false, 0x41005c4, 0x820, 0x65437),
  (false, 0x41005c4, 0x820, 0x654372),
  (false, 0x175c0000, 0x820, 0x76523)
]

def packetGroup_36 : List GatePacket := [
  (false, 0x175c0000, 0x820, 0x76524),
  (false, 0x175c0000, 0x820, 0x765243),
  (false, 0x15c0041, 0x820, 0x76423),
  (false, 0x15c0041, 0x820, 0x764253),
  (false, 0x80000, 0x820, 0x754263)
]

def packetGroup_37 : List GatePacket := [
  (false, 0x25c0082, 0x820, 0x75423),
  (false, 0x25c0082, 0x820, 0x754263),
  (false, 0x100000, 0x820, 0x654273),
  (false, 0x45c0104, 0x820, 0x654273),
  (false, 0x1000000, 0x820, 0x763254)
]

def packetGroup_38 : List GatePacket := [
  (false, 0x17040041, 0x820, 0x763254),
  (false, 0x2000000, 0x820, 0x753264),
  (false, 0x17080082, 0x820, 0x7532),
  (false, 0x17080082, 0x820, 0x75324),
  (false, 0x17080082, 0x820, 0x75326)
]

def packetGroup_39 : List GatePacket := [
  (false, 0x17080082, 0x820, 0x753264),
  (false, 0x17100104, 0x820, 0x65324),
  (false, 0x17100104, 0x820, 0x653274),
  (false, 0x30c00c3, 0x820, 0x74325),
  (false, 0x30c00c3, 0x820, 0x74326)
]

def packetGroup_40 : List GatePacket := [
  (false, 0x30c00c3, 0x820, 0x743265),
  (false, 0x5140145, 0x820, 0x64325),
  (false, 0x5140145, 0x820, 0x64327),
  (false, 0x5140145, 0x820, 0x643275),
  (false, 0x6180186, 0x820, 0x54326)
]

def packetGroup_41 : List GatePacket := [
  (false, 0x6180186, 0x820, 0x54327),
  (false, 0x6180186, 0x820, 0x543276),
  (true, 0x175c0017, 0x820, 0x76543),
  (true, 0x175c0017, 0x820, 0x765432),
  (true, 0x170005d7, 0x820, 0x76542)
]

def packetGroup_42 : List GatePacket := [
  (true, 0x170005d7, 0x820, 0x765423),
  (true, 0x5c05d7, 0x820, 0x76532),
  (true, 0x5c05d7, 0x820, 0x765324),
  (true, 0x16580596, 0x820, 0x76432),
  (true, 0x16580596, 0x820, 0x764325)
]

def packetGroup_43 : List GatePacket := [
  (true, 0x15540555, 0x820, 0x75432),
  (true, 0x15540555, 0x820, 0x754326),
  (true, 0x134c04d3, 0x820, 0x65432),
  (true, 0x134c04d3, 0x820, 0x654327),
  (false, 0x5d7, 0x820, 0x765431)
]

def packetGroup_44 : List GatePacket := [
  (false, 0x5d7, 0x820, 0x765432),
  (false, 0x5c0017, 0x820, 0x765421),
  (false, 0x5c0017, 0x820, 0x765423),
  (false, 0x17000017, 0x820, 0x765321),
  (false, 0x17000017, 0x820, 0x765324)
]

def packetGroup_45 : List GatePacket := [
  (false, 0x1040057, 0x820, 0x764325),
  (false, 0x2, 0x820, 0x754326),
  (false, 0x2080097, 0x820, 0x754326),
  (false, 0x4, 0x820, 0x654327),
  (false, 0x4100117, 0x820, 0x65432)
]

def packetGroup_46 : List GatePacket := [
  (false, 0x4100117, 0x820, 0x654321),
  (false, 0x4100117, 0x820, 0x654327),
  (false, 0x5c05c0, 0x820, 0x765412),
  (false, 0x5c05c0, 0x820, 0x765413),
  (false, 0x170005c0, 0x820, 0x765312)
]

def packetGroup_47 : List GatePacket := [
  (false, 0x170005c0, 0x820, 0x765314),
  (false, 0x40, 0x820, 0x764315),
  (false, 0x10405c1, 0x820, 0x76431),
  (false, 0x10405c1, 0x820, 0x764312),
  (false, 0x10405c1, 0x820, 0x764315)
]

def packetGroup_48 : List GatePacket := [
  (false, 0x80, 0x820, 0x754316),
  (false, 0x20805c2, 0x820, 0x754316),
  (false, 0x100, 0x820, 0x654317),
  (false, 0x41005c4, 0x820, 0x654317),
  (false, 0x175c0000, 0x820, 0x765213)
]

def packetGroup_49 : List GatePacket := [
  (false, 0x175c0000, 0x820, 0x765214),
  (false, 0x15c0041, 0x820, 0x76421),
  (false, 0x15c0041, 0x820, 0x764213),
  (false, 0x15c0041, 0x820, 0x764215),
  (false, 0x80000, 0x820, 0x754216)
]

def packetGroup_50 : List GatePacket := [
  (false, 0x25c0082, 0x820, 0x75421),
  (false, 0x25c0082, 0x820, 0x754213),
  (false, 0x25c0082, 0x820, 0x754216),
  (false, 0x100000, 0x820, 0x654217),
  (false, 0x45c0104, 0x820, 0x654217)
]

def packetGroup_51 : List GatePacket := [
  (false, 0x1000000, 0x820, 0x763215),
  (false, 0x17040041, 0x820, 0x763215),
  (false, 0x2000000, 0x820, 0x753216),
  (false, 0x17080082, 0x820, 0x75321),
  (false, 0x17080082, 0x820, 0x753214)
]

def packetGroup_52 : List GatePacket := [
  (false, 0x17080082, 0x820, 0x753216),
  (false, 0x17100104, 0x820, 0x65321),
  (false, 0x17100104, 0x820, 0x653214),
  (false, 0x17100104, 0x820, 0x653217),
  (false, 0x30c00c3, 0x820, 0x743215)
]

def packetGroup_53 : List GatePacket := [
  (false, 0x30c00c3, 0x820, 0x743216),
  (false, 0x5140145, 0x820, 0x643215),
  (false, 0x5140145, 0x820, 0x643217),
  (false, 0x6180186, 0x820, 0x543216),
  (false, 0x6180186, 0x820, 0x543217)
]

def packetGroup_54 : List GatePacket := [
  (true, 0x175c05c0, 0x820, 0x765432),
  (true, 0x175c0017, 0x820, 0x765431),
  (true, 0x170005d7, 0x820, 0x765421),
  (true, 0x5c05d7, 0x820, 0x765321),
  (true, 0x16580596, 0x820, 0x764321)
]

def packetGroup_55 : List GatePacket := [
  (true, 0x15540555, 0x820, 0x754321),
  (true, 0x134c04d3, 0x820, 0x654321),
  (false, 0x5d7, 0x820, 0x86531),
  (false, 0x5d7, 0x820, 0x86532),
  (false, 0x5d7, 0x820, 0x865321)
]

def packetGroup_56 : List GatePacket := [
  (false, 0x5c0017, 0x820, 0x86521),
  (false, 0x5c0017, 0x820, 0x86523),
  (false, 0x5c0017, 0x820, 0x865231),
  (false, 0x1040057, 0x820, 0x863251),
  (false, 0x2, 0x820, 0x853261)
]

def packetGroup_57 : List GatePacket := [
  (false, 0x2080097, 0x820, 0x85326),
  (false, 0x2080097, 0x820, 0x853261),
  (false, 0x10, 0x820, 0x653281),
  (false, 0x20805c2, 0x820, 0x85312),
  (false, 0x20805c2, 0x820, 0x853162)
]

def packetGroup_58 : List GatePacket := [
  (false, 0x15c0041, 0x820, 0x86215),
  (false, 0x15c0041, 0x820, 0x862153),
  (false, 0x80000, 0x820, 0x852163),
  (false, 0x25c0082, 0x820, 0x852163),
  (false, 0x30c00c3, 0x820, 0x83215)
]

def packetGroup_59 : List GatePacket := [
  (false, 0x30c00c3, 0x820, 0x83216),
  (false, 0x30c00c3, 0x820, 0x832165),
  (false, 0x12480492, 0x820, 0x53216),
  (false, 0x12480492, 0x820, 0x53218),
  (false, 0x12480492, 0x820, 0x532186)
]

def packetGroup_60 : List GatePacket := [
  (true, 0x175c0017, 0x820, 0x86531),
  (true, 0x175c0017, 0x820, 0x865312),
  (true, 0x170005d7, 0x820, 0x86521),
  (true, 0x170005d7, 0x820, 0x865213),
  (true, 0x16580596, 0x820, 0x86321)
]

def packetGroup_61 : List GatePacket := [
  (true, 0x16580596, 0x820, 0x863215),
  (true, 0x71c01c7, 0x820, 0x65321),
  (true, 0x71c01c7, 0x820, 0x653218),
  (false, 0x5d7, 0x820, 0x86541),
  (false, 0x5d7, 0x820, 0x86542)
]

def packetGroup_62 : List GatePacket := [
  (false, 0x5d7, 0x820, 0x865421),
  (false, 0x17000017, 0x820, 0x86521),
  (false, 0x17000017, 0x820, 0x86524),
  (false, 0x17000017, 0x820, 0x865241),
  (false, 0x1040057, 0x820, 0x864251)
]

def packetGroup_63 : List GatePacket := [
  (false, 0x2, 0x820, 0x854261),
  (false, 0x2080097, 0x820, 0x854261),
  (false, 0x10, 0x820, 0x654281),
  (false, 0x20805c2, 0x820, 0x8541),
  (false, 0x20805c2, 0x820, 0x85412)
]

def packetGroup_64 : List GatePacket := [
  (false, 0x20805c2, 0x820, 0x85416),
  (false, 0x20805c2, 0x820, 0x854162),
  (false, 0x1000000, 0x820, 0x862154),
  (false, 0x17040041, 0x820, 0x86215),
  (false, 0x17040041, 0x820, 0x862154)
]

def packetGroup_65 : List GatePacket := [
  (false, 0x2000000, 0x820, 0x852164),
  (false, 0x17080082, 0x820, 0x85214),
  (false, 0x17080082, 0x820, 0x852164),
  (false, 0x30c00c3, 0x820, 0x84215),
  (false, 0x30c00c3, 0x820, 0x84216)
]

def packetGroup_66 : List GatePacket := [
  (false, 0x30c00c3, 0x820, 0x842165),
  (false, 0x12480492, 0x820, 0x54216),
  (false, 0x12480492, 0x820, 0x54218),
  (false, 0x12480492, 0x820, 0x542186),
  (true, 0x175c0017, 0x820, 0x86541)
]

def packetGroup_67 : List GatePacket := [
  (true, 0x175c0017, 0x820, 0x865412),
  (true, 0x5c05d7, 0x820, 0x86521),
  (true, 0x5c05d7, 0x820, 0x865214),
  (true, 0x16580596, 0x820, 0x86421),
  (true, 0x16580596, 0x820, 0x864215)
]

def packetGroup_68 : List GatePacket := [
  (true, 0x71c01c7, 0x820, 0x65421),
  (true, 0x71c01c7, 0x820, 0x654218),
  (false, 0x5c0017, 0x820, 0x86541),
  (false, 0x5c0017, 0x820, 0x86543),
  (false, 0x5c0017, 0x820, 0x865431)
]

def packetGroup_69 : List GatePacket := [
  (false, 0x17000017, 0x820, 0x86531),
  (false, 0x17000017, 0x820, 0x86534),
  (false, 0x17000017, 0x820, 0x865341),
  (false, 0x1040057, 0x820, 0x86435),
  (false, 0x1040057, 0x820, 0x864351)
]

def packetGroup_70 : List GatePacket := [
  (false, 0x2, 0x820, 0x854361),
  (false, 0x2080097, 0x820, 0x854361),
  (false, 0x10, 0x820, 0x654381),
  (false, 0x10400417, 0x820, 0x65431),
  (false, 0x10400417, 0x820, 0x654381)
]

def packetGroup_71 : List GatePacket := [
  (false, 0x175c0000, 0x820, 0x86513),
  (false, 0x175c0000, 0x820, 0x86514),
  (false, 0x175c0000, 0x820, 0x865143),
  (false, 0x15c0041, 0x820, 0x864153),
  (false, 0x80000, 0x820, 0x854163)
]

def packetGroup_72 : List GatePacket := [
  (false, 0x25c0082, 0x820, 0x85416),
  (false, 0x25c0082, 0x820, 0x854163),
  (false, 0x400000, 0x820, 0x654183),
  (false, 0x105c0410, 0x820, 0x654183),
  (false, 0x1000000, 0x820, 0x863154)
]

def packetGroup_73 : List GatePacket := [
  (false, 0x17040041, 0x820, 0x863154),
  (false, 0x2000000, 0x820, 0x853164),
  (false, 0x17080082, 0x820, 0x85314),
  (false, 0x17080082, 0x820, 0x853164),
  (false, 0x10000000, 0x820, 0x653184)
]

def packetGroup_74 : List GatePacket := [
  (false, 0x17400410, 0x820, 0x6531),
  (false, 0x17400410, 0x820, 0x65314),
  (false, 0x17400410, 0x820, 0x65318),
  (false, 0x17400410, 0x820, 0x653184),
  (false, 0x30c00c3, 0x820, 0x84315)
]

def packetGroup_75 : List GatePacket := [
  (false, 0x30c00c3, 0x820, 0x84316),
  (false, 0x30c00c3, 0x820, 0x843165),
  (false, 0x11440451, 0x820, 0x64315),
  (false, 0x11440451, 0x820, 0x64318),
  (false, 0x11440451, 0x820, 0x643185)
]

def packetGroup_76 : List GatePacket := [
  (false, 0x12480492, 0x820, 0x54316),
  (false, 0x12480492, 0x820, 0x54318),
  (false, 0x12480492, 0x820, 0x543186),
  (true, 0x175c05c0, 0x820, 0x86543),
  (true, 0x175c05c0, 0x820, 0x865431)
]

def packetGroup_77 : List GatePacket := [
  (true, 0x170005d7, 0x820, 0x86541),
  (true, 0x170005d7, 0x820, 0x865413),
  (true, 0x5c05d7, 0x820, 0x86531),
  (true, 0x5c05d7, 0x820, 0x865314),
  (true, 0x16580596, 0x820, 0x86431)
]

def packetGroup_78 : List GatePacket := [
  (true, 0x16580596, 0x820, 0x864315),
  (true, 0x15540555, 0x820, 0x85431),
  (true, 0x15540555, 0x820, 0x854316),
  (true, 0x71c01c7, 0x820, 0x65431),
  (true, 0x71c01c7, 0x820, 0x654318)
]

def packetGroup_79 : List GatePacket := [
  (false, 0x5d7, 0x820, 0x865431),
  (false, 0x5d7, 0x820, 0x865432),
  (false, 0x5c0017, 0x820, 0x865421),
  (false, 0x5c0017, 0x820, 0x865423),
  (false, 0x17000017, 0x820, 0x865321)
]

def packetGroup_80 : List GatePacket := [
  (false, 0x17000017, 0x820, 0x865324),
  (false, 0x1040057, 0x820, 0x864325),
  (false, 0x2, 0x820, 0x854326),
  (false, 0x2080097, 0x820, 0x854326),
  (false, 0x10, 0x820, 0x654328)
]

def packetGroup_81 : List GatePacket := [
  (false, 0x20805c2, 0x820, 0x85431),
  (false, 0x20805c2, 0x820, 0x854312),
  (false, 0x20805c2, 0x820, 0x854316),
  (false, 0x175c0000, 0x820, 0x865213),
  (false, 0x175c0000, 0x820, 0x865214)
]

def packetGroup_82 : List GatePacket := [
  (false, 0x15c0041, 0x820, 0x864215),
  (false, 0x80000, 0x820, 0x854216),
  (false, 0x25c0082, 0x820, 0x854216),
  (false, 0x1000000, 0x820, 0x863215),
  (false, 0x17040041, 0x820, 0x863215)
]

def packetGroup_83 : List GatePacket := [
  (false, 0x2000000, 0x820, 0x853216),
  (false, 0x17080082, 0x820, 0x85321),
  (false, 0x17080082, 0x820, 0x853214),
  (false, 0x17080082, 0x820, 0x853216),
  (false, 0x30c00c3, 0x820, 0x843215)
]

def packetGroup_84 : List GatePacket := [
  (false, 0x30c00c3, 0x820, 0x843216),
  (false, 0x12480492, 0x820, 0x543216),
  (false, 0x12480492, 0x820, 0x543218),
  (true, 0x175c0017, 0x820, 0x865431),
  (true, 0x170005d7, 0x820, 0x865421)
]

def packetGroup_85 : List GatePacket := [
  (true, 0x5c05d7, 0x820, 0x865321),
  (true, 0x16580596, 0x820, 0x864321),
  (true, 0x71c01c7, 0x820, 0x654321),
  (false, 0x5d7, 0x820, 0x87631),
  (false, 0x5d7, 0x820, 0x87632)
]

def packetGroup_86 : List GatePacket := [
  (false, 0x5d7, 0x820, 0x876321),
  (false, 0x5c0017, 0x820, 0x87621),
  (false, 0x5c0017, 0x820, 0x87623),
  (false, 0x5c0017, 0x820, 0x876231),
  (false, 0x2, 0x820, 0x873261)
]

def packetGroup_87 : List GatePacket := [
  (false, 0x2080097, 0x820, 0x8732),
  (false, 0x2080097, 0x820, 0x87321),
  (false, 0x2080097, 0x820, 0x87326),
  (false, 0x2080097, 0x820, 0x873261),
  (false, 0x4, 0x820, 0x863271)
]

def packetGroup_88 : List GatePacket := [
  (false, 0x4100117, 0x820, 0x863271),
  (false, 0x10, 0x820, 0x763281),
  (false, 0x20805c2, 0x820, 0x873162),
  (false, 0x80000, 0x820, 0x872163),
  (false, 0x25c0082, 0x820, 0x87213)
]

def packetGroup_89 : List GatePacket := [
  (false, 0x25c0082, 0x820, 0x872163),
  (false, 0x100000, 0x820, 0x862173),
  (false, 0x45c0104, 0x820, 0x86217),
  (false, 0x45c0104, 0x820, 0x862173),
  (false, 0x6180186, 0x820, 0x83216)
]

def packetGroup_90 : List GatePacket := [
  (false, 0x6180186, 0x820, 0x83217),
  (false, 0x6180186, 0x820, 0x832176),
  (false, 0x12480492, 0x820, 0x73216),
  (false, 0x12480492, 0x820, 0x73218),
  (false, 0x12480492, 0x820, 0x732186)
]

def packetGroup_91 : List GatePacket := [
  (true, 0x175c0017, 0x820, 0x87631),
  (true, 0x175c0017, 0x820, 0x876312),
  (true, 0x170005d7, 0x820, 0x87621),
  (true, 0x170005d7, 0x820, 0x876213),
  (true, 0x134c04d3, 0x820, 0x86321)
]

def packetGroup_92 : List GatePacket := [
  (true, 0x134c04d3, 0x820, 0x863217),
  (true, 0x71c01c7, 0x820, 0x76321),
  (true, 0x71c01c7, 0x820, 0x763218),
  (false, 0x5d7, 0x820, 0x87641),
  (false, 0x5d7, 0x820, 0x87642)
]

def packetGroup_93 : List GatePacket := [
  (false, 0x5d7, 0x820, 0x876421),
  (false, 0x17000017, 0x820, 0x87621),
  (false, 0x17000017, 0x820, 0x87624),
  (false, 0x17000017, 0x820, 0x876241),
  (false, 0x2, 0x820, 0x874261)
]

def packetGroup_94 : List GatePacket := [
  (false, 0x2080097, 0x820, 0x87421),
  (false, 0x2080097, 0x820, 0x874261),
  (false, 0x4, 0x820, 0x864271),
  (false, 0x4100117, 0x820, 0x864271),
  (false, 0x10, 0x820, 0x764281)
]

def packetGroup_95 : List GatePacket := [
  (false, 0x20805c2, 0x820, 0x87416),
  (false, 0x20805c2, 0x820, 0x874162),
  (false, 0x2000000, 0x820, 0x872164),
  (false, 0x17080082, 0x820, 0x872164),
  (false, 0x17100104, 0x820, 0x86217)
]

def packetGroup_96 : List GatePacket := [
  (false, 0x17100104, 0x820, 0x862174),
  (false, 0x6180186, 0x820, 0x84216),
  (false, 0x6180186, 0x820, 0x84217),
  (false, 0x6180186, 0x820, 0x842176),
  (false, 0x12480492, 0x820, 0x74216)
]

def packetGroup_97 : List GatePacket := [
  (false, 0x12480492, 0x820, 0x74218),
  (false, 0x12480492, 0x820, 0x742186),
  (true, 0x175c0017, 0x820, 0x87641),
  (true, 0x175c0017, 0x820, 0x876412),
  (true, 0x5c05d7, 0x820, 0x87621)
]

def packetGroup_98 : List GatePacket := [
  (true, 0x5c05d7, 0x820, 0x876214),
  (true, 0x134c04d3, 0x820, 0x86421),
  (true, 0x134c04d3, 0x820, 0x864217),
  (true, 0x71c01c7, 0x820, 0x76421),
  (true, 0x71c01c7, 0x820, 0x764218)
]

def packetGroup_99 : List GatePacket := [
  (false, 0x5c0017, 0x820, 0x87641),
  (false, 0x5c0017, 0x820, 0x87643),
  (false, 0x5c0017, 0x820, 0x876431),
  (false, 0x17000017, 0x820, 0x87631),
  (false, 0x17000017, 0x820, 0x87634)
]

def packetGroup_100 : List GatePacket := [
  (false, 0x17000017, 0x820, 0x876341),
  (false, 0x2, 0x820, 0x874361),
  (false, 0x2080097, 0x820, 0x87431),
  (false, 0x2080097, 0x820, 0x874361),
  (false, 0x4, 0x820, 0x864371)
]

def packetGroup_101 : List GatePacket := [
  (false, 0x4100117, 0x820, 0x86437),
  (false, 0x4100117, 0x820, 0x864371),
  (false, 0x10, 0x820, 0x764381),
  (false, 0x10400417, 0x820, 0x764381),
  (false, 0x175c0000, 0x820, 0x87613)
]

def packetGroup_102 : List GatePacket := [
  (false, 0x175c0000, 0x820, 0x87614),
  (false, 0x175c0000, 0x820, 0x876143),
  (false, 0x80000, 0x820, 0x874163),
  (false, 0x25c0082, 0x820, 0x8741),
  (false, 0x25c0082, 0x820, 0x87413)
]

def packetGroup_103 : List GatePacket := [
  (false, 0x25c0082, 0x820, 0x87416),
  (false, 0x25c0082, 0x820, 0x874163),
  (false, 0x100000, 0x820, 0x864173),
  (false, 0x45c0104, 0x820, 0x864173),
  (false, 0x400000, 0x820, 0x764183)
]

def packetGroup_104 : List GatePacket := [
  (false, 0x105c0410, 0x820, 0x76413),
  (false, 0x105c0410, 0x820, 0x764183),
  (false, 0x2000000, 0x820, 0x873164),
  (false, 0x17080082, 0x820, 0x873164),
  (false, 0x17100104, 0x820, 0x863174)
]

def packetGroup_105 : List GatePacket := [
  (false, 0x10000000, 0x820, 0x763184),
  (false, 0x17400410, 0x820, 0x76318),
  (false, 0x17400410, 0x820, 0x763184),
  (false, 0x6180186, 0x820, 0x84316),
  (false, 0x6180186, 0x820, 0x84317)
]

def packetGroup_106 : List GatePacket := [
  (false, 0x6180186, 0x820, 0x843176),
  (false, 0x12480492, 0x820, 0x74316),
  (false, 0x12480492, 0x820, 0x74318),
  (false, 0x12480492, 0x820, 0x743186),
  (false, 0x14500514, 0x820, 0x64317)
]

def packetGroup_107 : List GatePacket := [
  (false, 0x14500514, 0x820, 0x64318),
  (false, 0x14500514, 0x820, 0x643187),
  (true, 0x175c05c0, 0x820, 0x87643),
  (true, 0x175c05c0, 0x820, 0x876431),
  (true, 0x170005d7, 0x820, 0x87641)
]

def packetGroup_108 : List GatePacket := [
  (true, 0x170005d7, 0x820, 0x876413),
  (true, 0x5c05d7, 0x820, 0x87631),
  (true, 0x5c05d7, 0x820, 0x876314),
  (true, 0x15540555, 0x820, 0x87431),
  (true, 0x15540555, 0x820, 0x874316)
]

def packetGroup_109 : List GatePacket := [
  (true, 0x134c04d3, 0x820, 0x86431),
  (true, 0x134c04d3, 0x820, 0x864317),
  (true, 0x71c01c7, 0x820, 0x76431),
  (true, 0x71c01c7, 0x820, 0x764318),
  (false, 0x5d7, 0x820, 0x876431)
]

def packetGroup_110 : List GatePacket := [
  (false, 0x5d7, 0x820, 0x876432),
  (false, 0x5c0017, 0x820, 0x876421),
  (false, 0x5c0017, 0x820, 0x876423),
  (false, 0x17000017, 0x820, 0x876321),
  (false, 0x17000017, 0x820, 0x876324)
]

def packetGroup_111 : List GatePacket := [
  (false, 0x2, 0x820, 0x874326),
  (false, 0x2080097, 0x820, 0x87432),
  (false, 0x2080097, 0x820, 0x874321),
  (false, 0x2080097, 0x820, 0x874326),
  (false, 0x4, 0x820, 0x864327)
]

def packetGroup_112 : List GatePacket := [
  (false, 0x4100117, 0x820, 0x864327),
  (false, 0x10, 0x820, 0x764328),
  (false, 0x20805c2, 0x820, 0x874316),
  (false, 0x175c0000, 0x820, 0x876213),
  (false, 0x175c0000, 0x820, 0x876214)
]

def packetGroup_113 : List GatePacket := [
  (false, 0x80000, 0x820, 0x874216),
  (false, 0x25c0082, 0x820, 0x87421),
  (false, 0x25c0082, 0x820, 0x874213),
  (false, 0x25c0082, 0x820, 0x874216),
  (false, 0x100000, 0x820, 0x864217)
]

def packetGroup_114 : List GatePacket := [
  (false, 0x45c0104, 0x820, 0x864217),
  (false, 0x2000000, 0x820, 0x873216),
  (false, 0x17080082, 0x820, 0x873216),
  (false, 0x17100104, 0x820, 0x863217),
  (false, 0x6180186, 0x820, 0x843216)
]

def packetGroup_115 : List GatePacket := [
  (false, 0x6180186, 0x820, 0x843217),
  (false, 0x12480492, 0x820, 0x743216),
  (false, 0x12480492, 0x820, 0x743218),
  (true, 0x175c0017, 0x820, 0x876431),
  (true, 0x170005d7, 0x820, 0x876421)
]

def packetGroup_116 : List GatePacket := [
  (true, 0x5c05d7, 0x820, 0x876321),
  (true, 0x134c04d3, 0x820, 0x864321),
  (true, 0x71c01c7, 0x820, 0x764321),
  (false, 0x5d7, 0x820, 0x876531),
  (false, 0x5d7, 0x820, 0x876532)
]

def packetGroup_117 : List GatePacket := [
  (false, 0x5d7, 0x820, 0x8765321),
  (false, 0x5c0017, 0x820, 0x876521),
  (false, 0x5c0017, 0x820, 0x876523),
  (false, 0x1040057, 0x820, 0x876321),
  (false, 0x2, 0x820, 0x875321)
]

def packetGroup_118 : List GatePacket := [
  (false, 0x2080097, 0x820, 0x87532),
  (false, 0x2080097, 0x820, 0x875321),
  (false, 0x2080097, 0x820, 0x875326),
  (false, 0x4, 0x820, 0x865321),
  (false, 0x4100117, 0x820, 0x865321)
]

def packetGroup_119 : List GatePacket := [
  (false, 0x10, 0x820, 0x765321),
  (false, 0x20805c2, 0x820, 0x875312),
  (false, 0x15c0041, 0x820, 0x87621),
  (false, 0x15c0041, 0x820, 0x876213),
  (false, 0x15c0041, 0x820, 0x876215)
]

def packetGroup_120 : List GatePacket := [
  (false, 0x80000, 0x820, 0x875213),
  (false, 0x25c0082, 0x820, 0x875213),
  (false, 0x100000, 0x820, 0x865213),
  (false, 0x45c0104, 0x820, 0x86521),
  (false, 0x45c0104, 0x820, 0x865213)
]

def packetGroup_121 : List GatePacket := [
  (false, 0x45c0104, 0x820, 0x865217),
  (false, 0x30c00c3, 0x820, 0x873215),
  (false, 0x30c00c3, 0x820, 0x873216),
  (false, 0x5140145, 0x820, 0x863215),
  (false, 0x5140145, 0x820, 0x863217)
]

def packetGroup_122 : List GatePacket := [
  (false, 0x6180186, 0x820, 0x853216),
  (false, 0x6180186, 0x820, 0x853217),
  (false, 0x12480492, 0x820, 0x753216),
  (false, 0x12480492, 0x820, 0x753218),
  (true, 0x175c0017, 0x820, 0x876531)
]

def packetGroup_123 : List GatePacket := [
  (true, 0x170005d7, 0x820, 0x876521),
  (true, 0x16580596, 0x820, 0x876321),
  (true, 0x134c04d3, 0x820, 0x865321),
  (true, 0x71c01c7, 0x820, 0x765321),
  (false, 0x5d7, 0x820, 0x876541)
]

def packetGroup_124 : List GatePacket := [
  (false, 0x5d7, 0x820, 0x876542),
  (false, 0x5d7, 0x820, 0x8765421),
  (false, 0x17000017, 0x820, 0x876521),
  (false, 0x17000017, 0x820, 0x876524),
  (false, 0x1040057, 0x820, 0x876421)
]

def packetGroup_125 : List GatePacket := [
  (false, 0x2, 0x820, 0x875421),
  (false, 0x2080097, 0x820, 0x875421),
  (false, 0x4, 0x820, 0x865421),
  (false, 0x4100117, 0x820, 0x865421),
  (false, 0x10, 0x820, 0x765421)
]

def packetGroup_126 : List GatePacket := [
  (false, 0x20805c2, 0x820, 0x87541),
  (false, 0x20805c2, 0x820, 0x875412),
  (false, 0x20805c2, 0x820, 0x875416),
  (false, 0x1000000, 0x820, 0x876214),
  (false, 0x17040041, 0x820, 0x87621)
]

def packetGroup_127 : List GatePacket := [
  (false, 0x17040041, 0x820, 0x876214),
  (false, 0x17040041, 0x820, 0x876215),
  (false, 0x2000000, 0x820, 0x875214),
  (false, 0x17080082, 0x820, 0x875214),
  (false, 0x17100104, 0x820, 0x86521)
]

def packetGroup_128 : List GatePacket := [
  (false, 0x17100104, 0x820, 0x865214),
  (false, 0x17100104, 0x820, 0x865217),
  (false, 0x30c00c3, 0x820, 0x874215),
  (false, 0x30c00c3, 0x820, 0x874216),
  (false, 0x5140145, 0x820, 0x864215)
]

def packetGroup_129 : List GatePacket := [
  (false, 0x5140145, 0x820, 0x864217),
  (false, 0x6180186, 0x820, 0x854216),
  (false, 0x6180186, 0x820, 0x854217),
  (false, 0x12480492, 0x820, 0x754216),
  (false, 0x12480492, 0x820, 0x754218)
]

def packetGroup_130 : List GatePacket := [
  (true, 0x175c0017, 0x820, 0x876541),
  (true, 0x5c05d7, 0x820, 0x876521),
  (true, 0x16580596, 0x820, 0x876421),
  (true, 0x134c04d3, 0x820, 0x865421),
  (true, 0x71c01c7, 0x820, 0x765421)
]

def packetGroup_131 : List GatePacket := [
  (false, 0x5c0017, 0x820, 0x876541),
  (false, 0x5c0017, 0x820, 0x876543),
  (false, 0x17000017, 0x820, 0x876531),
  (false, 0x17000017, 0x820, 0x876534),
  (false, 0x1040057, 0x820, 0x87643)
]

def packetGroup_132 : List GatePacket := [
  (false, 0x1040057, 0x820, 0x876431),
  (false, 0x1040057, 0x820, 0x876435),
  (false, 0x2, 0x820, 0x875431),
  (false, 0x2080097, 0x820, 0x875431),
  (false, 0x4, 0x820, 0x865431)
]

def packetGroup_133 : List GatePacket := [
  (false, 0x4100117, 0x820, 0x86543),
  (false, 0x4100117, 0x820, 0x865431),
  (false, 0x4100117, 0x820, 0x865437),
  (false, 0x10, 0x820, 0x765431),
  (false, 0x10400417, 0x820, 0x765431)
]

def packetGroup_134 : List GatePacket := [
  (false, 0x175c0000, 0x820, 0x876513),
  (false, 0x175c0000, 0x820, 0x876514),
  (false, 0x15c0041, 0x820, 0x876413),
  (false, 0x80000, 0x820, 0x875413),
  (false, 0x25c0082, 0x820, 0x87541)
]

def packetGroup_135 : List GatePacket := [
  (false, 0x25c0082, 0x820, 0x875413),
  (false, 0x25c0082, 0x820, 0x875416),
  (false, 0x100000, 0x820, 0x865413),
  (false, 0x45c0104, 0x820, 0x865413),
  (false, 0x400000, 0x820, 0x765413)
]

def packetGroup_136 : List GatePacket := [
  (false, 0x105c0410, 0x820, 0x765413),
  (false, 0x1000000, 0x820, 0x876314),
  (false, 0x17040041, 0x820, 0x876314),
  (false, 0x2000000, 0x820, 0x875314),
  (false, 0x17080082, 0x820, 0x875314)
]

def packetGroup_137 : List GatePacket := [
  (false, 0x17100104, 0x820, 0x865314),
  (false, 0x10000000, 0x820, 0x765314),
  (false, 0x17400410, 0x820, 0x76531),
  (false, 0x17400410, 0x820, 0x765314),
  (false, 0x17400410, 0x820, 0x765318)
]

def packetGroup_138 : List GatePacket := [
  (false, 0x30c00c3, 0x820, 0x874315),
  (false, 0x30c00c3, 0x820, 0x874316),
  (false, 0x5140145, 0x820, 0x864315),
  (false, 0x5140145, 0x820, 0x864317),
  (false, 0x11440451, 0x820, 0x764315)
]

def packetGroup_139 : List GatePacket := [
  (false, 0x11440451, 0x820, 0x764318),
  (false, 0x6180186, 0x820, 0x854316),
  (false, 0x6180186, 0x820, 0x854317),
  (false, 0x12480492, 0x820, 0x754316),
  (false, 0x12480492, 0x820, 0x754318)
]

def packetGroup_140 : List GatePacket := [
  (false, 0x14500514, 0x820, 0x654317),
  (false, 0x14500514, 0x820, 0x654318),
  (true, 0x175c05c0, 0x820, 0x876543),
  (true, 0x170005d7, 0x820, 0x876541),
  (true, 0x5c05d7, 0x820, 0x876531)
]

def packetGroup_141 : List GatePacket := [
  (true, 0x16580596, 0x820, 0x876431),
  (true, 0x15540555, 0x820, 0x875431),
  (true, 0x134c04d3, 0x820, 0x865431),
  (true, 0x71c01c7, 0x820, 0x765431),
  (false, 0x5d7, 0x820, 0x87654321)
]

def packetGroup_142 : List GatePacket := [
  (false, 0x5c0017, 0x820, 0x87654231),
  (false, 0x17000017, 0x820, 0x87653241),
  (false, 0x1040057, 0x820, 0x876432),
  (false, 0x1040057, 0x820, 0x8764321),
  (false, 0x1040057, 0x820, 0x8764325)
]

def packetGroup_143 : List GatePacket := [
  (false, 0x1040057, 0x820, 0x87643251),
  (false, 0x2, 0x820, 0x875432),
  (false, 0x2, 0x820, 0x87543261),
  (false, 0x2080097, 0x820, 0x875432),
  (false, 0x2080097, 0x820, 0x8754321)
]

def packetGroup_144 : List GatePacket := [
  (false, 0x2080097, 0x820, 0x8754326),
  (false, 0x2080097, 0x820, 0x87543261),
  (false, 0x4, 0x820, 0x865432),
  (false, 0x4, 0x820, 0x86543271),
  (false, 0x4100117, 0x820, 0x865432)
]

def packetGroup_145 : List GatePacket := [
  (false, 0x4100117, 0x820, 0x8654321),
  (false, 0x4100117, 0x820, 0x8654327),
  (false, 0x4100117, 0x820, 0x86543271),
  (false, 0x10, 0x820, 0x765432),
  (false, 0x10, 0x820, 0x76543281)
]

def packetGroup_146 : List GatePacket := [
  (false, 0x20805c2, 0x820, 0x875431),
  (false, 0x20805c2, 0x820, 0x8754312),
  (false, 0x20805c2, 0x820, 0x8754316),
  (false, 0x20805c2, 0x820, 0x87543162),
  (false, 0x175c0000, 0x820, 0x8765213)
]

def packetGroup_147 : List GatePacket := [
  (false, 0x175c0000, 0x820, 0x8765214),
  (false, 0x175c0000, 0x820, 0x87652143),
  (false, 0x15c0041, 0x820, 0x876421),
  (false, 0x15c0041, 0x820, 0x8764213),
  (false, 0x15c0041, 0x820, 0x8764215)
]

def packetGroup_148 : List GatePacket := [
  (false, 0x15c0041, 0x820, 0x87642153),
  (false, 0x80000, 0x820, 0x875421),
  (false, 0x80000, 0x820, 0x87542163),
  (false, 0x25c0082, 0x820, 0x875421),
  (false, 0x25c0082, 0x820, 0x8754213)
]

def packetGroup_149 : List GatePacket := [
  (false, 0x25c0082, 0x820, 0x8754216),
  (false, 0x25c0082, 0x820, 0x87542163),
  (false, 0x100000, 0x820, 0x865421),
  (false, 0x100000, 0x820, 0x8654217),
  (false, 0x100000, 0x820, 0x86542173)
]

def packetGroup_150 : List GatePacket := [
  (false, 0x45c0104, 0x820, 0x865421),
  (false, 0x45c0104, 0x820, 0x8654213),
  (false, 0x45c0104, 0x820, 0x8654217),
  (false, 0x45c0104, 0x820, 0x86542173),
  (false, 0x1000000, 0x820, 0x876321)
]

def packetGroup_151 : List GatePacket := [
  (false, 0x1000000, 0x820, 0x8763215),
  (false, 0x1000000, 0x820, 0x87632154),
  (false, 0x17040041, 0x820, 0x876321),
  (false, 0x17040041, 0x820, 0x8763214),
  (false, 0x17040041, 0x820, 0x8763215)
]

def packetGroup_152 : List GatePacket := [
  (false, 0x17040041, 0x820, 0x87632154),
  (false, 0x2000000, 0x820, 0x875321),
  (false, 0x2000000, 0x820, 0x87532164),
  (false, 0x17080082, 0x820, 0x875321),
  (false, 0x17080082, 0x820, 0x8753214)
]

def packetGroup_153 : List GatePacket := [
  (false, 0x17080082, 0x820, 0x8753216),
  (false, 0x17080082, 0x820, 0x87532164),
  (false, 0x17100104, 0x820, 0x865321),
  (false, 0x17100104, 0x820, 0x8653214),
  (false, 0x17100104, 0x820, 0x8653217)
]

def packetGroup_154 : List GatePacket := [
  (false, 0x17100104, 0x820, 0x86532174),
  (false, 0x30c00c3, 0x820, 0x87432165),
  (false, 0x5140145, 0x820, 0x86432175),
  (false, 0x6180186, 0x820, 0x85432176),
  (false, 0x12480492, 0x820, 0x75432186)
]

def packetGroup_155 : List GatePacket := [
  (true, 0x175c0017, 0x820, 0x8765431),
  (true, 0x175c0017, 0x820, 0x87654312),
  (true, 0x170005d7, 0x820, 0x8765421),
  (true, 0x170005d7, 0x820, 0x87654213),
  (true, 0x5c05d7, 0x820, 0x8765321)
]

def packetGroup_156 : List GatePacket := [
  (true, 0x5c05d7, 0x820, 0x87653214),
  (true, 0x16580596, 0x820, 0x8764321),
  (true, 0x16580596, 0x820, 0x87643215),
  (true, 0x134c04d3, 0x820, 0x8654321),
  (true, 0x134c04d3, 0x820, 0x86543217)
]

def packetGroup_157 : List GatePacket := [
  (true, 0x71c01c7, 0x820, 0x7654321),
  (true, 0x71c01c7, 0x820, 0x76543218)
]

def packetGroups : List (List GatePacket) := [packetGroup_0, packetGroup_1, packetGroup_2, packetGroup_3, packetGroup_4, packetGroup_5, packetGroup_6, packetGroup_7, packetGroup_8, packetGroup_9, packetGroup_10, packetGroup_11, packetGroup_12, packetGroup_13, packetGroup_14, packetGroup_15, packetGroup_16, packetGroup_17, packetGroup_18, packetGroup_19, packetGroup_20, packetGroup_21, packetGroup_22, packetGroup_23, packetGroup_24, packetGroup_25, packetGroup_26, packetGroup_27, packetGroup_28, packetGroup_29, packetGroup_30, packetGroup_31, packetGroup_32, packetGroup_33, packetGroup_34, packetGroup_35, packetGroup_36, packetGroup_37, packetGroup_38, packetGroup_39, packetGroup_40, packetGroup_41, packetGroup_42, packetGroup_43, packetGroup_44, packetGroup_45, packetGroup_46, packetGroup_47, packetGroup_48, packetGroup_49, packetGroup_50, packetGroup_51, packetGroup_52, packetGroup_53, packetGroup_54, packetGroup_55, packetGroup_56, packetGroup_57, packetGroup_58, packetGroup_59, packetGroup_60, packetGroup_61, packetGroup_62, packetGroup_63, packetGroup_64, packetGroup_65, packetGroup_66, packetGroup_67, packetGroup_68, packetGroup_69, packetGroup_70, packetGroup_71, packetGroup_72, packetGroup_73, packetGroup_74, packetGroup_75, packetGroup_76, packetGroup_77, packetGroup_78, packetGroup_79, packetGroup_80, packetGroup_81, packetGroup_82, packetGroup_83, packetGroup_84, packetGroup_85, packetGroup_86, packetGroup_87, packetGroup_88, packetGroup_89, packetGroup_90, packetGroup_91, packetGroup_92, packetGroup_93, packetGroup_94, packetGroup_95, packetGroup_96, packetGroup_97, packetGroup_98, packetGroup_99, packetGroup_100, packetGroup_101, packetGroup_102, packetGroup_103, packetGroup_104, packetGroup_105, packetGroup_106, packetGroup_107, packetGroup_108, packetGroup_109, packetGroup_110, packetGroup_111, packetGroup_112, packetGroup_113, packetGroup_114, packetGroup_115, packetGroup_116, packetGroup_117, packetGroup_118, packetGroup_119, packetGroup_120, packetGroup_121, packetGroup_122, packetGroup_123, packetGroup_124, packetGroup_125, packetGroup_126, packetGroup_127, packetGroup_128, packetGroup_129, packetGroup_130, packetGroup_131, packetGroup_132, packetGroup_133, packetGroup_134, packetGroup_135, packetGroup_136, packetGroup_137, packetGroup_138, packetGroup_139, packetGroup_140, packetGroup_141, packetGroup_142, packetGroup_143, packetGroup_144, packetGroup_145, packetGroup_146, packetGroup_147, packetGroup_148, packetGroup_149, packetGroup_150, packetGroup_151, packetGroup_152, packetGroup_153, packetGroup_154, packetGroup_155, packetGroup_156, packetGroup_157]

def frame_0 : St := ⟨0, 0x820, decodeTail Diagonal10_inputs 16 0x765321⟩
def window_0 : List GatePacket := (packetGroups.flatten.drop 0).take 54

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowExact_0 : window_0.map unpacked =
    symmetricOneKids permutations inputRoles lanes cell pairBits guard 8 frame_0 := by decide +kernel

def frame_1 : St := ⟨0, 0x820, decodeTail Diagonal10_inputs 16 0x765421⟩
def window_1 : List GatePacket := (packetGroups.flatten.drop 54).take 54

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowExact_1 : window_1.map unpacked =
    symmetricOneKids permutations inputRoles lanes cell pairBits guard 8 frame_1 := by decide +kernel

def frame_2 : St := ⟨0, 0x820, decodeTail Diagonal10_inputs 16 0x765431⟩
def window_2 : List GatePacket := (packetGroups.flatten.drop 108).take 55

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowExact_2 : window_2.map unpacked =
    symmetricOneKids permutations inputRoles lanes cell pairBits guard 8 frame_2 := by decide +kernel

def frame_3 : St := ⟨0, 0x820, decodeTail Diagonal10_inputs 16 0x765432⟩
def window_3 : List GatePacket := (packetGroups.flatten.drop 163).take 56

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowExact_3 : window_3.map unpacked =
    symmetricOneKids permutations inputRoles lanes cell pairBits guard 8 frame_3 := by decide +kernel

def frame_4 : St := ⟨0, 0x820, decodeTail Diagonal10_inputs 16 0x7654321⟩
def window_4 : List GatePacket := (packetGroups.flatten.drop 219).take 58

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowExact_4 : window_4.map unpacked =
    symmetricOneKids permutations inputRoles lanes cell pairBits guard 8 frame_4 := by decide +kernel

def frame_5 : St := ⟨0, 0x820, decodeTail Diagonal10_inputs 16 0x865321⟩
def window_5 : List GatePacket := (packetGroups.flatten.drop 277).take 31

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowExact_5 : window_5.map unpacked =
    symmetricOneKids permutations inputRoles lanes cell pairBits guard 8 frame_5 := by decide +kernel

def frame_6 : St := ⟨0, 0x820, decodeTail Diagonal10_inputs 16 0x865421⟩
def window_6 : List GatePacket := (packetGroups.flatten.drop 308).take 34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowExact_6 : window_6.map unpacked =
    symmetricOneKids permutations inputRoles lanes cell pairBits guard 8 frame_6 := by decide +kernel

def frame_7 : St := ⟨0, 0x820, decodeTail Diagonal10_inputs 16 0x865431⟩
def window_7 : List GatePacket := (packetGroups.flatten.drop 342).take 53

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowExact_7 : window_7.map unpacked =
    symmetricOneKids permutations inputRoles lanes cell pairBits guard 8 frame_7 := by decide +kernel

def frame_8 : St := ⟨0, 0x820, decodeTail Diagonal10_inputs 16 0x865432⟩
def window_8 : List GatePacket := (packetGroups.flatten.drop 395).take 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowExact_8 : window_8.map unpacked =
    symmetricOneKids permutations inputRoles lanes cell pairBits guard 8 frame_8 := by decide +kernel

def frame_9 : St := ⟨0, 0x820, decodeTail Diagonal10_inputs 16 0x8654321⟩
def window_9 : List GatePacket := (packetGroups.flatten.drop 395).take 33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowExact_9 : window_9.map unpacked =
    symmetricOneKids permutations inputRoles lanes cell pairBits guard 8 frame_9 := by decide +kernel

def frame_10 : St := ⟨0, 0x820, decodeTail Diagonal10_inputs 16 0x875321⟩
def window_10 : List GatePacket := (packetGroups.flatten.drop 428).take 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowExact_10 : window_10.map unpacked =
    symmetricOneKids permutations inputRoles lanes cell pairBits guard 8 frame_10 := by decide +kernel

def frame_11 : St := ⟨0, 0x820, decodeTail Diagonal10_inputs 16 0x875421⟩
def window_11 : List GatePacket := (packetGroups.flatten.drop 428).take 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowExact_11 : window_11.map unpacked =
    symmetricOneKids permutations inputRoles lanes cell pairBits guard 8 frame_11 := by decide +kernel

def frame_12 : St := ⟨0, 0x820, decodeTail Diagonal10_inputs 16 0x875431⟩
def window_12 : List GatePacket := (packetGroups.flatten.drop 428).take 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowExact_12 : window_12.map unpacked =
    symmetricOneKids permutations inputRoles lanes cell pairBits guard 8 frame_12 := by decide +kernel

def frame_13 : St := ⟨0, 0x820, decodeTail Diagonal10_inputs 16 0x875432⟩
def window_13 : List GatePacket := (packetGroups.flatten.drop 428).take 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowExact_13 : window_13.map unpacked =
    symmetricOneKids permutations inputRoles lanes cell pairBits guard 8 frame_13 := by decide +kernel

def frame_14 : St := ⟨0, 0x820, decodeTail Diagonal10_inputs 16 0x8754321⟩
def window_14 : List GatePacket := (packetGroups.flatten.drop 428).take 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowExact_14 : window_14.map unpacked =
    symmetricOneKids permutations inputRoles lanes cell pairBits guard 8 frame_14 := by decide +kernel

def frame_15 : St := ⟨0, 0x820, decodeTail Diagonal10_inputs 16 0x876321⟩
def window_15 : List GatePacket := (packetGroups.flatten.drop 428).take 35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowExact_15 : window_15.map unpacked =
    symmetricOneKids permutations inputRoles lanes cell pairBits guard 8 frame_15 := by decide +kernel

def frame_16 : St := ⟨0, 0x820, decodeTail Diagonal10_inputs 16 0x876421⟩
def window_16 : List GatePacket := (packetGroups.flatten.drop 463).take 32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowExact_16 : window_16.map unpacked =
    symmetricOneKids permutations inputRoles lanes cell pairBits guard 8 frame_16 := by decide +kernel

def frame_17 : St := ⟨0, 0x820, decodeTail Diagonal10_inputs 16 0x876431⟩
def window_17 : List GatePacket := (packetGroups.flatten.drop 495).take 54

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowExact_17 : window_17.map unpacked =
    symmetricOneKids permutations inputRoles lanes cell pairBits guard 8 frame_17 := by decide +kernel

def frame_18 : St := ⟨0, 0x820, decodeTail Diagonal10_inputs 16 0x876432⟩
def window_18 : List GatePacket := (packetGroups.flatten.drop 549).take 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowExact_18 : window_18.map unpacked =
    symmetricOneKids permutations inputRoles lanes cell pairBits guard 8 frame_18 := by decide +kernel

def frame_19 : St := ⟨0, 0x820, decodeTail Diagonal10_inputs 16 0x8764321⟩
def window_19 : List GatePacket := (packetGroups.flatten.drop 549).take 34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowExact_19 : window_19.map unpacked =
    symmetricOneKids permutations inputRoles lanes cell pairBits guard 8 frame_19 := by decide +kernel

def frame_20 : St := ⟨0, 0x820, decodeTail Diagonal10_inputs 16 0x8765321⟩
def window_20 : List GatePacket := (packetGroups.flatten.drop 583).take 36

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowExact_20 : window_20.map unpacked =
    symmetricOneKids permutations inputRoles lanes cell pairBits guard 8 frame_20 := by decide +kernel

def frame_21 : St := ⟨0, 0x820, decodeTail Diagonal10_inputs 16 0x8765421⟩
def window_21 : List GatePacket := (packetGroups.flatten.drop 619).take 36

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowExact_21 : window_21.map unpacked =
    symmetricOneKids permutations inputRoles lanes cell pairBits guard 8 frame_21 := by decide +kernel

def frame_22 : St := ⟨0, 0x820, decodeTail Diagonal10_inputs 16 0x8765431⟩
def window_22 : List GatePacket := (packetGroups.flatten.drop 655).take 54

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowExact_22 : window_22.map unpacked =
    symmetricOneKids permutations inputRoles lanes cell pairBits guard 8 frame_22 := by decide +kernel

def frame_23 : St := ⟨0, 0x820, decodeTail Diagonal10_inputs 16 0x8765432⟩
def window_23 : List GatePacket := (packetGroups.flatten.drop 709).take 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowExact_23 : window_23.map unpacked =
    symmetricOneKids permutations inputRoles lanes cell pairBits guard 8 frame_23 := by decide +kernel

def frame_24 : St := ⟨0, 0x820, decodeTail Diagonal10_inputs 16 0x87654321⟩
def window_24 : List GatePacket := (packetGroups.flatten.drop 709).take 78

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowExact_24 : window_24.map unpacked =
    symmetricOneKids permutations inputRoles lanes cell pairBits guard 8 frame_24 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootsVerified : roots = [frame_0, frame_1, frame_2, frame_3, frame_4, frame_5, frame_6, frame_7, frame_8, frame_9, frame_10, frame_11, frame_12, frame_13, frame_14, frame_15, frame_16, frame_17, frame_18, frame_19, frame_20, frame_21, frame_22, frame_23, frame_24] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma windowsCover : packetGroups.flatten = ([window_0, window_1, window_2, window_3, window_4, window_5, window_6, window_7, window_8, window_9, window_10, window_11, window_12, window_13, window_14, window_15, window_16, window_17, window_18, window_19, window_20, window_21, window_22, window_23, window_24] : List (List GatePacket)).flatten :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem enumerate_exactly : packetGroups.flatten.map unpacked = first := by
  rw [windowsCover, List.map_flatten, first, rootsVerified]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.flatMap_cons, List.flatMap_nil,
    windowExact_0, windowExact_1, windowExact_2, windowExact_3, windowExact_4, windowExact_5, windowExact_6, windowExact_7, windowExact_8, windowExact_9, windowExact_10, windowExact_11, windowExact_12, windowExact_13, windowExact_14, windowExact_15, windowExact_16, windowExact_17, windowExact_18, windowExact_19, windowExact_20, windowExact_21, windowExact_22, windowExact_23, windowExact_24]

theorem assemble (all : packetGroups.all (fun group => group.all (batchCompute 8)) = true) :
    roots.all refinedResult = true := by
  apply expandRefined permutations roles lanes cell target neg pairBits guard 6 roots labelCheck
  change first.all (fun c => !fastRefined roles lanes cell target neg pairBits guard 8 c.1 c.2) = true
  rw [← enumerate_exactly]
  apply List.all_eq_true.mpr
  intro s hm
  obtain ⟨packet, item, rfl⟩ := List.mem_map.mp hm
  obtain ⟨group, choice, element⟩ := List.mem_flatten.mp item
  rw [← constants_checked]
  exact List.all_eq_true.mp (List.all_eq_true.mp all group choice) packet element

end PEqualNP.Lease125030FastLower.Diagonal10
