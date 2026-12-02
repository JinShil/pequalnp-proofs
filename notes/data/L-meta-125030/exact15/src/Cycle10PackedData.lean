import Cycle10Data
import PackedFront
import RefinedRoot

namespace PEqualNP.Lease125030FastLower.Cycle10
open PEqualNP.Lease125030FastLower
def frozenInputs : List Nat := [0xf, 0x3c0, 0x3c0000, 0xf000000, 0x1040041, 0x2080082, 0x4100104, 0x8200208]
def frozenBanks : List (Nat × List Nat) := [
  (0xd3403cf, [0xf, 0x3c0, 0x340000, 0xd000000, 0x1040041, 0x82, 0x4100104, 0x8200208]),
  (0xb3c03cb, [0xb, 0x3c0, 0x3c0000, 0xb000000, 0x1040041, 0x2080082, 0x100100, 0x8200208])
]

def unpacked (input : GatePacket) : Bool × St :=
  decodePacket Cycle10_inputs cell target lanes input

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
  prove_submat_refined Cycle10_valid validCuts legalSymmetries checked

def packetGroup_0 : List GatePacket := [
  (false, 0x3cf, 0x820, 0x76531),
  (false, 0x3cf, 0x820, 0x76532),
  (false, 0x3cf, 0x820, 0x765321),
  (false, 0x3c000f, 0x820, 0x76521),
  (false, 0x3c000f, 0x820, 0x76523)
]

def packetGroup_1 : List GatePacket := [
  (false, 0x3c000f, 0x820, 0x765231),
  (false, 0x1, 0x820, 0x763251),
  (false, 0x104004f, 0x820, 0x763251),
  (false, 0x2, 0x820, 0x753261),
  (false, 0x208008f, 0x820, 0x75326)
]

def packetGroup_2 : List GatePacket := [
  (false, 0x208008f, 0x820, 0x753261),
  (false, 0x410010f, 0x820, 0x65321),
  (false, 0x410010f, 0x820, 0x653271),
  (false, 0x3c03c0, 0x820, 0x76512),
  (false, 0x3c03c0, 0x820, 0x76513)
]

def packetGroup_3 : List GatePacket := [
  (false, 0x3c03c0, 0x820, 0x765132),
  (false, 0x40, 0x820, 0x763152),
  (false, 0x10403c1, 0x820, 0x76312),
  (false, 0x10403c1, 0x820, 0x763152),
  (false, 0x80, 0x820, 0x753162)
]

def packetGroup_4 : List GatePacket := [
  (false, 0x20803c2, 0x820, 0x753162),
  (false, 0x100, 0x820, 0x653172),
  (false, 0x41003c4, 0x820, 0x653172),
  (false, 0x40000, 0x820, 0x762153),
  (false, 0x13c0041, 0x820, 0x76215)
]

def packetGroup_5 : List GatePacket := [
  (false, 0x13c0041, 0x820, 0x762153),
  (false, 0x23c0082, 0x820, 0x752163),
  (false, 0x100000, 0x820, 0x652173),
  (false, 0x43c0104, 0x820, 0x6521),
  (false, 0x43c0104, 0x820, 0x65213)
]

def packetGroup_6 : List GatePacket := [
  (false, 0x43c0104, 0x820, 0x65217),
  (false, 0x43c0104, 0x820, 0x652173),
  (false, 0x30c00c3, 0x820, 0x73215),
  (false, 0x30c00c3, 0x820, 0x73216),
  (false, 0x30c00c3, 0x820, 0x732165)
]

def packetGroup_7 : List GatePacket := [
  (false, 0x5140145, 0x820, 0x63215),
  (false, 0x5140145, 0x820, 0x63217),
  (false, 0x5140145, 0x820, 0x632175),
  (false, 0x6180186, 0x820, 0x53216),
  (false, 0x6180186, 0x820, 0x53217)
]

def packetGroup_8 : List GatePacket := [
  (false, 0x6180186, 0x820, 0x532176),
  (true, 0xf3c03c0, 0x820, 0x76532),
  (true, 0xf3c03c0, 0x820, 0x765321),
  (true, 0xf3c000f, 0x820, 0x76531),
  (true, 0xf3c000f, 0x820, 0x765312)
]

def packetGroup_9 : List GatePacket := [
  (true, 0xf0003cf, 0x820, 0x76521),
  (true, 0xf0003cf, 0x820, 0x765213),
  (true, 0xe38038e, 0x820, 0x76321),
  (true, 0xe38038e, 0x820, 0x763215),
  (true, 0xd34034d, 0x820, 0x75321)
]

def packetGroup_10 : List GatePacket := [
  (true, 0xd34034d, 0x820, 0x753216),
  (true, 0xb2c02cb, 0x820, 0x65321),
  (true, 0xb2c02cb, 0x820, 0x653217),
  (false, 0x3cf, 0x820, 0x765431),
  (false, 0x3cf, 0x820, 0x765432)
]

def packetGroup_11 : List GatePacket := [
  (false, 0x3c000f, 0x820, 0x765421),
  (false, 0x3c000f, 0x820, 0x765423),
  (false, 0xf00000f, 0x820, 0x765321),
  (false, 0xf00000f, 0x820, 0x765324),
  (false, 0x1, 0x820, 0x764325)
]

def packetGroup_12 : List GatePacket := [
  (false, 0x104004f, 0x820, 0x764325),
  (false, 0x2, 0x820, 0x754326),
  (false, 0x208008f, 0x820, 0x754326),
  (false, 0x410010f, 0x820, 0x65432),
  (false, 0x410010f, 0x820, 0x654321)
]

def packetGroup_13 : List GatePacket := [
  (false, 0x410010f, 0x820, 0x654327),
  (false, 0x3c03c0, 0x820, 0x765412),
  (false, 0x3c03c0, 0x820, 0x765413),
  (false, 0x40, 0x820, 0x764315),
  (false, 0x10403c1, 0x820, 0x76431)
]

def packetGroup_14 : List GatePacket := [
  (false, 0x10403c1, 0x820, 0x764312),
  (false, 0x10403c1, 0x820, 0x764315),
  (false, 0x80, 0x820, 0x754316),
  (false, 0x20803c2, 0x820, 0x754316),
  (false, 0x100, 0x820, 0x654317)
]

def packetGroup_15 : List GatePacket := [
  (false, 0x13c0041, 0x820, 0x764215),
  (false, 0x30c00c3, 0x820, 0x743215),
  (false, 0x30c00c3, 0x820, 0x743216),
  (false, 0x5140145, 0x820, 0x643215),
  (false, 0x5140145, 0x820, 0x643217)
]

def packetGroup_16 : List GatePacket := [
  (true, 0xf0003cf, 0x820, 0x765421),
  (true, 0x3c03cf, 0x820, 0x765321),
  (true, 0xd34034d, 0x820, 0x754321),
  (true, 0xb2c02cb, 0x820, 0x654321),
  (false, 0x3cf, 0x820, 0x86531)
]

def packetGroup_17 : List GatePacket := [
  (false, 0x3cf, 0x820, 0x86532),
  (false, 0x3cf, 0x820, 0x865321),
  (false, 0x3c000f, 0x820, 0x86521),
  (false, 0x3c000f, 0x820, 0x86523),
  (false, 0x3c000f, 0x820, 0x865231)
]

def packetGroup_18 : List GatePacket := [
  (false, 0x1, 0x820, 0x863251),
  (false, 0x104004f, 0x820, 0x863251),
  (false, 0x2, 0x820, 0x853261),
  (false, 0x208008f, 0x820, 0x85326),
  (false, 0x208008f, 0x820, 0x853261)
]

def packetGroup_19 : List GatePacket := [
  (false, 0x8, 0x820, 0x653281),
  (false, 0x820020f, 0x820, 0x6532),
  (false, 0x820020f, 0x820, 0x65321),
  (false, 0x820020f, 0x820, 0x65328),
  (false, 0x820020f, 0x820, 0x653281)
]

def packetGroup_20 : List GatePacket := [
  (false, 0x3c03c0, 0x820, 0x86512),
  (false, 0x3c03c0, 0x820, 0x86513),
  (false, 0x3c03c0, 0x820, 0x865132),
  (false, 0x40, 0x820, 0x863152),
  (false, 0x10403c1, 0x820, 0x863152)
]

def packetGroup_21 : List GatePacket := [
  (false, 0x80, 0x820, 0x853162),
  (false, 0x20803c2, 0x820, 0x85312),
  (false, 0x20803c2, 0x820, 0x853162),
  (false, 0x200, 0x820, 0x653182),
  (false, 0x82003c8, 0x820, 0x653182)
]

def packetGroup_22 : List GatePacket := [
  (false, 0x40000, 0x820, 0x862153),
  (false, 0x13c0041, 0x820, 0x86215),
  (false, 0x13c0041, 0x820, 0x862153),
  (false, 0x23c0082, 0x820, 0x852163),
  (false, 0x200000, 0x820, 0x652183)
]

def packetGroup_23 : List GatePacket := [
  (false, 0x83c0208, 0x820, 0x65213),
  (false, 0x83c0208, 0x820, 0x652183),
  (false, 0x30c00c3, 0x820, 0x83215),
  (false, 0x30c00c3, 0x820, 0x83216),
  (false, 0x30c00c3, 0x820, 0x832165)
]

def packetGroup_24 : List GatePacket := [
  (false, 0x9240249, 0x820, 0x63215),
  (false, 0x9240249, 0x820, 0x63218),
  (false, 0x9240249, 0x820, 0x632185),
  (false, 0xa28028a, 0x820, 0x53216),
  (false, 0xa28028a, 0x820, 0x53218)
]

def packetGroup_25 : List GatePacket := [
  (false, 0xa28028a, 0x820, 0x532186),
  (true, 0xf3c03c0, 0x820, 0x86532),
  (true, 0xf3c03c0, 0x820, 0x865321),
  (true, 0xf3c000f, 0x820, 0x86531),
  (true, 0xf3c000f, 0x820, 0x865312)
]

def packetGroup_26 : List GatePacket := [
  (true, 0xf0003cf, 0x820, 0x86521),
  (true, 0xf0003cf, 0x820, 0x865213),
  (true, 0xe38038e, 0x820, 0x86321),
  (true, 0xe38038e, 0x820, 0x863215),
  (true, 0xd34034d, 0x820, 0x85321)
]

def packetGroup_27 : List GatePacket := [
  (true, 0xd34034d, 0x820, 0x853216),
  (true, 0x71c01c7, 0x820, 0x65321),
  (true, 0x71c01c7, 0x820, 0x653218),
  (false, 0x3cf, 0x820, 0x876531),
  (false, 0x3cf, 0x820, 0x876532)
]

def packetGroup_28 : List GatePacket := [
  (false, 0x3c000f, 0x820, 0x876521),
  (false, 0x3c000f, 0x820, 0x876523),
  (false, 0x1, 0x820, 0x876321),
  (false, 0x104004f, 0x820, 0x876321),
  (false, 0x2, 0x820, 0x875321)
]

def packetGroup_29 : List GatePacket := [
  (false, 0x208008f, 0x820, 0x87532),
  (false, 0x208008f, 0x820, 0x875321),
  (false, 0x208008f, 0x820, 0x875326),
  (false, 0x8, 0x820, 0x765321),
  (false, 0x40, 0x820, 0x876312)
]

def packetGroup_30 : List GatePacket := [
  (false, 0x10403c1, 0x820, 0x876312),
  (false, 0x80, 0x820, 0x875312),
  (false, 0x20803c2, 0x820, 0x875312),
  (false, 0x13c0041, 0x820, 0x87621),
  (false, 0x13c0041, 0x820, 0x876213)
]

def packetGroup_31 : List GatePacket := [
  (false, 0x13c0041, 0x820, 0x876215),
  (false, 0x23c0082, 0x820, 0x875213),
  (false, 0x30c00c3, 0x820, 0x873215),
  (false, 0x30c00c3, 0x820, 0x873216),
  (false, 0x5140145, 0x820, 0x863215)
]

def packetGroup_32 : List GatePacket := [
  (false, 0x5140145, 0x820, 0x863217),
  (false, 0x9240249, 0x820, 0x763215),
  (false, 0x9240249, 0x820, 0x763218),
  (false, 0x6180186, 0x820, 0x853216),
  (false, 0x6180186, 0x820, 0x853217)
]

def packetGroup_33 : List GatePacket := [
  (true, 0xf3c000f, 0x820, 0x876531),
  (true, 0xf0003cf, 0x820, 0x876521),
  (true, 0xb2c02cb, 0x820, 0x865321),
  (true, 0x71c01c7, 0x820, 0x765321),
  (false, 0x3cf, 0x820, 0x87654321)
]

def packetGroup_34 : List GatePacket := [
  (false, 0x3c000f, 0x820, 0x87654231),
  (false, 0x1, 0x820, 0x876432),
  (false, 0x1, 0x820, 0x87643251),
  (false, 0x104004f, 0x820, 0x876432),
  (false, 0x104004f, 0x820, 0x8764321)
]

def packetGroup_35 : List GatePacket := [
  (false, 0x104004f, 0x820, 0x8764325),
  (false, 0x104004f, 0x820, 0x87643251),
  (false, 0x13c0041, 0x820, 0x876421),
  (false, 0x13c0041, 0x820, 0x8764213),
  (false, 0x13c0041, 0x820, 0x8764215)
]

def packetGroup_36 : List GatePacket := [
  (false, 0x13c0041, 0x820, 0x87642153),
  (false, 0x30c00c3, 0x820, 0x87432165),
  (false, 0x5140145, 0x820, 0x86432175),
  (true, 0x3c03cf, 0x820, 0x8765321),
  (true, 0x3c03cf, 0x820, 0x87653214)
]

def packetGroup_37 : List GatePacket := [
  (true, 0x71c01c7, 0x820, 0x7654321),
  (true, 0x71c01c7, 0x820, 0x76543218)
]

def packetGroups : List (List GatePacket) := [packetGroup_0, packetGroup_1, packetGroup_2, packetGroup_3, packetGroup_4, packetGroup_5, packetGroup_6, packetGroup_7, packetGroup_8, packetGroup_9, packetGroup_10, packetGroup_11, packetGroup_12, packetGroup_13, packetGroup_14, packetGroup_15, packetGroup_16, packetGroup_17, packetGroup_18, packetGroup_19, packetGroup_20, packetGroup_21, packetGroup_22, packetGroup_23, packetGroup_24, packetGroup_25, packetGroup_26, packetGroup_27, packetGroup_28, packetGroup_29, packetGroup_30, packetGroup_31, packetGroup_32, packetGroup_33, packetGroup_34, packetGroup_35, packetGroup_36, packetGroup_37]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem enumerate_exactly : packetGroups.flatten.map unpacked = first := by decide +kernel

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

end PEqualNP.Lease125030FastLower.Cycle10
