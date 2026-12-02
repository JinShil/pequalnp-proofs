import PlainOneData
import PackedFront
import RefinedRoot

namespace PEqualNP.Lease125030FastLower.PlainOne
open PEqualNP.Lease125030FastLower
def frozenInputs : List Nat := [0x1f, 0x7c0, 0x7c0000, 0x1f000000, 0x1040041, 0x2080082, 0x4100104, 0x8200208, 0x10400410]
def frozenBanks : List (Nat × List Nat) := [
  (0x1e78079e, [0x1e, 0x780, 0x780000, 0x1e000000, 0x2080082, 0x4100104, 0x8200208, 0x10400410]),
  (0x1d74075d, [0x1d, 0x740, 0x740000, 0x1d000000, 0x1040041, 0x4100104, 0x8200208, 0x10400410]),
  (0x1b6c06db, [0x1b, 0x6c0, 0x6c0000, 0x1b000000, 0x1040041, 0x2080082, 0x8200208, 0x10400410]),
  (0x175c05d7, [0x17, 0x5c0, 0x5c0000, 0x17000000, 0x1040041, 0x2080082, 0x4100104, 0x10400410]),
  (0xf3c03cf, [0xf, 0x3c0, 0x3c0000, 0xf000000, 0x1040041, 0x2080082, 0x4100104, 0x8200208])
]

def unpacked (input : GatePacket) : Bool × St :=
  decodePacket PlainOne_inputs cell target lanes input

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
  prove_submat_refined PlainOne_valid validCuts legalSymmetries checked

def packetGroup_0 : List GatePacket := [
  (false, 0x7df, 0x21820820, 0x876531),
  (false, 0x7df, 0x21820820, 0x876532),
  (false, 0x7df, 0x21820820, 0x8765321),
  (false, 0x7c001f, 0x21820820, 0x876521),
  (false, 0x7c001f, 0x21820820, 0x876523)
]

def packetGroup_1 : List GatePacket := [
  (false, 0x7c001f, 0x21820820, 0x8765231),
  (false, 0x10407c1, 0x21820820, 0x876312),
  (false, 0x17c0041, 0x21820820, 0x87621),
  (false, 0x17c0041, 0x21820820, 0x876213),
  (false, 0x27c0082, 0x21820820, 0x875213)
]

def packetGroup_2 : List GatePacket := [
  (true, 0x1f7c001f, 0x21820820, 0x876531),
  (true, 0x1f7c001f, 0x21820820, 0x8765312),
  (true, 0x1f0007df, 0x21820820, 0x876521),
  (true, 0x1f0007df, 0x21820820, 0x8765213),
  (false, 0x7df, 0x21820820, 0x876541)
]

def packetGroup_3 : List GatePacket := [
  (false, 0x7df, 0x21820820, 0x876542),
  (false, 0x7df, 0x21820820, 0x8765421),
  (false, 0x410011f, 0x21820820, 0x865421),
  (false, 0x1f0007c0, 0x21820820, 0x876512),
  (false, 0x1f0007c0, 0x21820820, 0x876514)
]

def packetGroup_4 : List GatePacket := [
  (false, 0x1f0007c0, 0x21820820, 0x8765142),
  (false, 0x10407c1, 0x21820820, 0x876412),
  (false, 0x82007c8, 0x21820820, 0x76541),
  (false, 0x82007c8, 0x21820820, 0x765412),
  (true, 0x1f7c07c0, 0x21820820, 0x876542)
]

def packetGroup_5 : List GatePacket := [
  (true, 0x1f7c07c0, 0x21820820, 0x8765421),
  (true, 0x7c07df, 0x21820820, 0x876521),
  (true, 0x7c07df, 0x21820820, 0x8765214),
  (false, 0x7df, 0x21820820, 0x8765431),
  (false, 0x7df, 0x21820820, 0x8765432)
]

def packetGroup_6 : List GatePacket := [
  (false, 0x7df, 0x21820820, 0x87654321),
  (false, 0x7c001f, 0x21820820, 0x8765421),
  (false, 0x7c001f, 0x21820820, 0x8765423),
  (false, 0x7c001f, 0x21820820, 0x87654231),
  (false, 0x1f0007c0, 0x21820820, 0x8765312)
]

def packetGroup_7 : List GatePacket := [
  (false, 0x1f0007c0, 0x21820820, 0x8765314),
  (false, 0x1f0007c0, 0x21820820, 0x87653142),
  (false, 0x10407c1, 0x21820820, 0x876431),
  (false, 0x10407c1, 0x21820820, 0x8764312),
  (false, 0x17c0041, 0x21820820, 0x876421)
]

def packetGroup_8 : List GatePacket := [
  (false, 0x17c0041, 0x21820820, 0x8764213),
  (true, 0x1f0007df, 0x21820820, 0x8765421),
  (true, 0x1f0007df, 0x21820820, 0x87654213),
  (true, 0x7c07df, 0x21820820, 0x8765321),
  (true, 0x7c07df, 0x21820820, 0x87653214)
]

def packetGroup_9 : List GatePacket := [
  (false, 0x7df, 0x20860820, 0x976531),
  (false, 0x7df, 0x20860820, 0x976532),
  (false, 0x7df, 0x20860820, 0x9765321),
  (false, 0x7c001f, 0x20860820, 0x976521),
  (false, 0x7c001f, 0x20860820, 0x976523)
]

def packetGroup_10 : List GatePacket := [
  (false, 0x7c001f, 0x20860820, 0x9765231),
  (false, 0x410011f, 0x20860820, 0x965321),
  (false, 0x1040041f, 0x20860820, 0x765321),
  (false, 0x7c07c0, 0x20860820, 0x976512),
  (false, 0x7c07c0, 0x20860820, 0x976513)
]

def packetGroup_11 : List GatePacket := [
  (false, 0x7c07c0, 0x20860820, 0x9765132),
  (false, 0x10407c1, 0x20860820, 0x976312),
  (false, 0x104007d0, 0x20860820, 0x76531),
  (false, 0x104007d0, 0x20860820, 0x765312),
  (false, 0x47c0104, 0x20860820, 0x96521)
]

def packetGroup_12 : List GatePacket := [
  (false, 0x47c0104, 0x20860820, 0x965213),
  (true, 0x1f7c07c0, 0x20860820, 0x976532),
  (true, 0x1f7c07c0, 0x20860820, 0x9765321),
  (true, 0x1f7c001f, 0x20860820, 0x976531),
  (true, 0x1f7c001f, 0x20860820, 0x9765312)
]

def packetGroup_13 : List GatePacket := [
  (true, 0x1f0007df, 0x20860820, 0x976521),
  (true, 0x1f0007df, 0x20860820, 0x9765213),
  (false, 0x7df, 0x20860820, 0x976541),
  (false, 0x7df, 0x20860820, 0x976542),
  (false, 0x7df, 0x20860820, 0x9765421)
]

def packetGroup_14 : List GatePacket := [
  (false, 0x1f00001f, 0x20860820, 0x976521),
  (false, 0x1f00001f, 0x20860820, 0x976524),
  (false, 0x1f00001f, 0x20860820, 0x9765241),
  (false, 0x410011f, 0x20860820, 0x965421),
  (false, 0x1040041f, 0x20860820, 0x76542)
]

def packetGroup_15 : List GatePacket := [
  (false, 0x1040041f, 0x20860820, 0x765421),
  (false, 0x1f0007c0, 0x20860820, 0x976512),
  (false, 0x1f0007c0, 0x20860820, 0x976514),
  (false, 0x1f0007c0, 0x20860820, 0x9765142),
  (false, 0x10407c1, 0x20860820, 0x976412)
]

def packetGroup_16 : List GatePacket := [
  (false, 0x104007d0, 0x20860820, 0x765412),
  (false, 0x1f040041, 0x20860820, 0x97621),
  (false, 0x1f040041, 0x20860820, 0x976214),
  (true, 0x1f7c07c0, 0x20860820, 0x976542),
  (true, 0x1f7c07c0, 0x20860820, 0x9765421)
]

def packetGroup_17 : List GatePacket := [
  (true, 0x1f7c001f, 0x20860820, 0x976541),
  (true, 0x1f7c001f, 0x20860820, 0x9765412),
  (true, 0x7c07df, 0x20860820, 0x976521),
  (true, 0x7c07df, 0x20860820, 0x9765214),
  (false, 0x7c07c0, 0x20860820, 0x976542)
]

def packetGroup_18 : List GatePacket := [
  (false, 0x7c07c0, 0x20860820, 0x976543),
  (false, 0x7c07c0, 0x20860820, 0x9765432),
  (false, 0x1f0007c0, 0x20860820, 0x976532),
  (false, 0x1f0007c0, 0x20860820, 0x976534),
  (false, 0x1f0007c0, 0x20860820, 0x9765342)
]

def packetGroup_19 : List GatePacket := [
  (false, 0x10407c1, 0x20860820, 0x97643),
  (false, 0x10407c1, 0x20860820, 0x976432),
  (false, 0x104007d0, 0x20860820, 0x765432),
  (false, 0x1f7c0000, 0x20860820, 0x976523),
  (false, 0x1f7c0000, 0x20860820, 0x976524)
]

def packetGroup_20 : List GatePacket := [
  (false, 0x1f7c0000, 0x20860820, 0x9765243),
  (false, 0x47c0104, 0x20860820, 0x965423),
  (false, 0x1f040041, 0x20860820, 0x976324),
  (true, 0x1f7c001f, 0x20860820, 0x976543),
  (true, 0x1f7c001f, 0x20860820, 0x9765432)
]

def packetGroup_21 : List GatePacket := [
  (true, 0x1f0007df, 0x20860820, 0x976542),
  (true, 0x1f0007df, 0x20860820, 0x9765423),
  (true, 0x7c07df, 0x20860820, 0x976532),
  (true, 0x7c07df, 0x20860820, 0x9765324),
  (false, 0x7df, 0x20860820, 0x9765431)
]

def packetGroup_22 : List GatePacket := [
  (false, 0x7df, 0x20860820, 0x9765432),
  (false, 0x7df, 0x20860820, 0x97654321),
  (false, 0x7c001f, 0x20860820, 0x9765421),
  (false, 0x7c001f, 0x20860820, 0x9765423),
  (false, 0x7c001f, 0x20860820, 0x97654231)
]

def packetGroup_23 : List GatePacket := [
  (false, 0x1f00001f, 0x20860820, 0x9765321),
  (false, 0x1f00001f, 0x20860820, 0x9765324),
  (false, 0x1f00001f, 0x20860820, 0x97653241),
  (false, 0x410011f, 0x20860820, 0x965432),
  (false, 0x410011f, 0x20860820, 0x9654321)
]

def packetGroup_24 : List GatePacket := [
  (false, 0x1040041f, 0x20860820, 0x765432),
  (false, 0x1040041f, 0x20860820, 0x7654321),
  (false, 0x7c07c0, 0x20860820, 0x9765412),
  (false, 0x7c07c0, 0x20860820, 0x9765413),
  (false, 0x7c07c0, 0x20860820, 0x97654132)
]

def packetGroup_25 : List GatePacket := [
  (false, 0x1f0007c0, 0x20860820, 0x9765312),
  (false, 0x1f0007c0, 0x20860820, 0x9765314),
  (false, 0x1f0007c0, 0x20860820, 0x97653142),
  (false, 0x10407c1, 0x20860820, 0x976431),
  (false, 0x10407c1, 0x20860820, 0x9764312)
]

def packetGroup_26 : List GatePacket := [
  (false, 0x104007d0, 0x20860820, 0x765431),
  (false, 0x104007d0, 0x20860820, 0x7654312),
  (false, 0x1f7c0000, 0x20860820, 0x9765213),
  (false, 0x1f7c0000, 0x20860820, 0x9765214),
  (false, 0x1f7c0000, 0x20860820, 0x97652143)
]

def packetGroup_27 : List GatePacket := [
  (false, 0x47c0104, 0x20860820, 0x965421),
  (false, 0x47c0104, 0x20860820, 0x9654213),
  (false, 0x1f040041, 0x20860820, 0x976321),
  (false, 0x1f040041, 0x20860820, 0x9763214),
  (true, 0x1f7c07c0, 0x20860820, 0x9765432)
]

def packetGroup_28 : List GatePacket := [
  (true, 0x1f7c07c0, 0x20860820, 0x97654321),
  (true, 0x1f7c001f, 0x20860820, 0x9765431),
  (true, 0x1f7c001f, 0x20860820, 0x97654312),
  (true, 0x1f0007df, 0x20860820, 0x9765421),
  (true, 0x1f0007df, 0x20860820, 0x97654213)
]

def packetGroup_29 : List GatePacket := [
  (true, 0x7c07df, 0x20860820, 0x9765321),
  (true, 0x7c07df, 0x20860820, 0x97653214),
  (false, 0x7df, 0x20821820, 0x986531),
  (false, 0x7df, 0x20821820, 0x986532),
  (false, 0x7df, 0x20821820, 0x9865321)
]

def packetGroup_30 : List GatePacket := [
  (false, 0x7c001f, 0x20821820, 0x986521),
  (false, 0x7c001f, 0x20821820, 0x986523),
  (false, 0x7c001f, 0x20821820, 0x9865231),
  (false, 0x820021f, 0x20821820, 0x96532),
  (false, 0x820021f, 0x20821820, 0x965321)
]

def packetGroup_31 : List GatePacket := [
  (false, 0x1040041f, 0x20821820, 0x865321),
  (false, 0x7c07c0, 0x20821820, 0x986512),
  (false, 0x7c07c0, 0x20821820, 0x986513),
  (false, 0x7c07c0, 0x20821820, 0x9865132),
  (false, 0x20807c2, 0x20821820, 0x985312)
]

def packetGroup_32 : List GatePacket := [
  (false, 0x87c0208, 0x20821820, 0x965213),
  (true, 0x1f7c07c0, 0x20821820, 0x986532),
  (true, 0x1f7c07c0, 0x20821820, 0x9865321),
  (true, 0x1f7c001f, 0x20821820, 0x986531),
  (true, 0x1f7c001f, 0x20821820, 0x9865312)
]

def packetGroup_33 : List GatePacket := [
  (true, 0x1f0007df, 0x20821820, 0x986521),
  (true, 0x1f0007df, 0x20821820, 0x9865213),
  (false, 0x7df, 0x20820820, 0x9876531),
  (false, 0x7df, 0x20820820, 0x9876532),
  (false, 0x7df, 0x20820820, 0x98765321)
]

def packetGroup_34 : List GatePacket := [
  (false, 0x7c001f, 0x20820820, 0x9876521),
  (false, 0x7c001f, 0x20820820, 0x9876523),
  (false, 0x7c001f, 0x20820820, 0x98765231),
  (false, 0x104005f, 0x20820820, 0x9876321),
  (false, 0x208009f, 0x20820820, 0x987532)
]

def packetGroup_35 : List GatePacket := [
  (false, 0x208009f, 0x20820820, 0x9875321),
  (false, 0x1040041f, 0x20820820, 0x8765321),
  (false, 0x10407c1, 0x20820820, 0x9876312),
  (false, 0x20807c2, 0x20820820, 0x9875312),
  (false, 0x104007d0, 0x20820820, 0x876531)
]

def packetGroup_36 : List GatePacket := [
  (false, 0x104007d0, 0x20820820, 0x8765312),
  (false, 0x17c0041, 0x20820820, 0x987621),
  (false, 0x17c0041, 0x20820820, 0x9876213),
  (false, 0x27c0082, 0x20820820, 0x9875213),
  (true, 0x1f7c001f, 0x20820820, 0x9876531)
]

def packetGroup_37 : List GatePacket := [
  (true, 0x1f7c001f, 0x20820820, 0x98765312),
  (true, 0x1f0007df, 0x20820820, 0x9876521),
  (true, 0x1f0007df, 0x20820820, 0x98765213),
  (false, 0x7df, 0x20820820, 0x9876541),
  (false, 0x7df, 0x20820820, 0x9876542)
]

def packetGroup_38 : List GatePacket := [
  (false, 0x7df, 0x20820820, 0x98765421),
  (false, 0x104005f, 0x20820820, 0x9876421),
  (false, 0x410011f, 0x20820820, 0x9865421),
  (false, 0x1040041f, 0x20820820, 0x876542),
  (false, 0x1040041f, 0x20820820, 0x8765421)
]

def packetGroup_39 : List GatePacket := [
  (false, 0x1f0007c0, 0x20820820, 0x9876512),
  (false, 0x1f0007c0, 0x20820820, 0x9876514),
  (false, 0x1f0007c0, 0x20820820, 0x98765142),
  (false, 0x10407c1, 0x20820820, 0x9876412),
  (false, 0x20807c2, 0x20820820, 0x987541)
]

def packetGroup_40 : List GatePacket := [
  (false, 0x20807c2, 0x20820820, 0x9875412),
  (false, 0x41007c4, 0x20820820, 0x9865412),
  (false, 0x82007c8, 0x20820820, 0x976541),
  (false, 0x82007c8, 0x20820820, 0x9765412),
  (false, 0x104007d0, 0x20820820, 0x8765412)
]

def packetGroup_41 : List GatePacket := [
  (true, 0x1f7c07c0, 0x20820820, 0x9876542),
  (true, 0x1f7c07c0, 0x20820820, 0x98765421),
  (true, 0x7c07df, 0x20820820, 0x9876521),
  (true, 0x7c07df, 0x20820820, 0x98765214),
  (false, 0x7df, 0x20820820, 0x98765431)
]

def packetGroup_42 : List GatePacket := [
  (false, 0x7df, 0x20820820, 0x98765432),
  (false, 0x7df, 0x20820820, 0x987654321),
  (false, 0x7c001f, 0x20820820, 0x98765421),
  (false, 0x7c001f, 0x20820820, 0x98765423),
  (false, 0x7c001f, 0x20820820, 0x987654231)
]

def packetGroup_43 : List GatePacket := [
  (false, 0x104005f, 0x20820820, 0x9876432),
  (false, 0x104005f, 0x20820820, 0x98764321),
  (false, 0x1040041f, 0x20820820, 0x8765432),
  (false, 0x1040041f, 0x20820820, 0x87654321),
  (false, 0x1f0007c0, 0x20820820, 0x98765312)
]

def packetGroup_44 : List GatePacket := [
  (false, 0x1f0007c0, 0x20820820, 0x98765314),
  (false, 0x1f0007c0, 0x20820820, 0x987653142),
  (false, 0x10407c1, 0x20820820, 0x9876431),
  (false, 0x10407c1, 0x20820820, 0x98764312),
  (false, 0x20807c2, 0x20820820, 0x9875431)
]

def packetGroup_45 : List GatePacket := [
  (false, 0x20807c2, 0x20820820, 0x98754312),
  (false, 0x104007d0, 0x20820820, 0x8765431),
  (false, 0x104007d0, 0x20820820, 0x87654312),
  (false, 0x17c0041, 0x20820820, 0x9876421),
  (false, 0x17c0041, 0x20820820, 0x98764213)
]

def packetGroup_46 : List GatePacket := [
  (true, 0x1f0007df, 0x20820820, 0x98765421),
  (true, 0x1f0007df, 0x20820820, 0x987654213),
  (true, 0x7c07df, 0x20820820, 0x98765321),
  (true, 0x7c07df, 0x20820820, 0x987653214)
]

def packetGroups : List (List GatePacket) := [packetGroup_0, packetGroup_1, packetGroup_2, packetGroup_3, packetGroup_4, packetGroup_5, packetGroup_6, packetGroup_7, packetGroup_8, packetGroup_9, packetGroup_10, packetGroup_11, packetGroup_12, packetGroup_13, packetGroup_14, packetGroup_15, packetGroup_16, packetGroup_17, packetGroup_18, packetGroup_19, packetGroup_20, packetGroup_21, packetGroup_22, packetGroup_23, packetGroup_24, packetGroup_25, packetGroup_26, packetGroup_27, packetGroup_28, packetGroup_29, packetGroup_30, packetGroup_31, packetGroup_32, packetGroup_33, packetGroup_34, packetGroup_35, packetGroup_36, packetGroup_37, packetGroup_38, packetGroup_39, packetGroup_40, packetGroup_41, packetGroup_42, packetGroup_43, packetGroup_44, packetGroup_45, packetGroup_46]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem enumerate_exactly : packetGroups.flatten.map unpacked = first := by decide +kernel

theorem assemble (all : packetGroups.all (fun group => group.all (batchCompute 10)) = true) :
    roots.all refinedResult = true := by
  apply expandRefined permutations roles lanes cell target neg pairBits guard 8 roots labelCheck
  change first.all (fun c => !fastRefined roles lanes cell target neg pairBits guard 10 c.1 c.2) = true
  rw [← enumerate_exactly]
  apply List.all_eq_true.mpr
  intro s hm
  obtain ⟨packet, item, rfl⟩ := List.mem_map.mp hm
  obtain ⟨group, choice, element⟩ := List.mem_flatten.mp item
  rw [← constants_checked]
  exact List.all_eq_true.mp (List.all_eq_true.mp all group choice) packet element

end PEqualNP.Lease125030FastLower.PlainOne
