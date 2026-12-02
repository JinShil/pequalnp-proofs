import R5Supporte79e40039Data
import PackedFront
import RefinedRoot

namespace PEqualNP.Lease125030FastLower.R5Supporte79e40039
open PEqualNP.Lease125030FastLower
def frozenInputs : List Nat := [0x39, 0xe40000, 0x39000000, 0x41040001, 0x208200008, 0x410400010, 0x820800020]
def frozenBanks : List (Nat × List Nat) := [
  
]

def unpacked (input : GatePacket) : Bool × St :=
  decodePacket R5Supporte79e40039_inputs cell target lanes input

abbrev batchCompute (k : Nat) (p : GatePacket) : Bool :=
  let s := unpacked p
  !runRefined frozenInputs frozenBanks lanes 9 7 cell target neg pairBits guard k s.1 s.2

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
  prove_submat_refined R5Supporte79e40039_valid validCuts legalSymmetries checked

def packetGroup_0 : List GatePacket := [
  (false, 0xe40039, 0x0, 0x65431),
  (false, 0xe40039, 0x0, 0x65432),
  (false, 0xe40039, 0x0, 0x654321),
  (false, 0x39000039, 0x0, 0x65421),
  (false, 0x39000039, 0x0, 0x65423),
  (false, 0x39000039, 0x0, 0x654231)
]

def packetGroup_1 : List GatePacket := [
  (false, 0x1, 0x0, 0x653241),
  (false, 0x41040039, 0x0, 0x65324),
  (false, 0x41040039, 0x0, 0x653241),
  (false, 0x8, 0x0, 0x643251),
  (false, 0x10, 0x0, 0x543261),
  (false, 0x410400039, 0x0, 0x5432)
]

def packetGroup_2 : List GatePacket := [
  (false, 0x410400039, 0x0, 0x54321),
  (false, 0x410400039, 0x0, 0x54326),
  (false, 0x410400039, 0x0, 0x543261),
  (false, 0x41e40001, 0x0, 0x65312),
  (false, 0x41e40001, 0x0, 0x653142),
  (false, 0x1000000, 0x0, 0x652143)
]

def packetGroup_3 : List GatePacket := [
  (false, 0x79040001, 0x0, 0x652143),
  (false, 0x10000000, 0x0, 0x542163),
  (false, 0x439400010, 0x0, 0x54213),
  (false, 0x439400010, 0x0, 0x542163),
  (false, 0x249240009, 0x0, 0x63214),
  (false, 0x249240009, 0x0, 0x63215)
]

def packetGroup_4 : List GatePacket := [
  (false, 0x249240009, 0x0, 0x632154),
  (false, 0x451440011, 0x0, 0x53214),
  (false, 0x451440011, 0x0, 0x53216),
  (false, 0x451440011, 0x0, 0x532164),
  (true, 0xe79000039, 0x0, 0x65431),
  (true, 0xe79000039, 0x0, 0x654312)
]

def packetGroup_5 : List GatePacket := [
  (true, 0xe40e40039, 0x0, 0x65421),
  (true, 0xe40e40039, 0x0, 0x654213),
  (true, 0xc71c40031, 0x0, 0x64321),
  (true, 0xc71c40031, 0x0, 0x643215),
  (true, 0xa69a40029, 0x0, 0x54321),
  (true, 0xa69a40029, 0x0, 0x543216)
]

def packetGroup_6 : List GatePacket := [
  (false, 0xe40039, 0x0, 0x75431),
  (false, 0xe40039, 0x0, 0x75432),
  (false, 0xe40039, 0x0, 0x754321),
  (false, 0x39000039, 0x0, 0x75421),
  (false, 0x39000039, 0x0, 0x75423),
  (false, 0x39000039, 0x0, 0x754231)
]

def packetGroup_7 : List GatePacket := [
  (false, 0x1, 0x0, 0x753241),
  (false, 0x41040039, 0x0, 0x75324),
  (false, 0x41040039, 0x0, 0x753241),
  (false, 0x8, 0x0, 0x743251),
  (false, 0x20, 0x0, 0x543271),
  (false, 0x820800039, 0x0, 0x54321)
]

def packetGroup_8 : List GatePacket := [
  (false, 0x820800039, 0x0, 0x543271),
  (false, 0x41e40001, 0x0, 0x75312),
  (false, 0x41e40001, 0x0, 0x753142),
  (false, 0x1000000, 0x0, 0x752143),
  (false, 0x79040001, 0x0, 0x752143),
  (false, 0x20000000, 0x0, 0x542173)
]

def packetGroup_9 : List GatePacket := [
  (false, 0x839800020, 0x0, 0x5421),
  (false, 0x839800020, 0x0, 0x54213),
  (false, 0x839800020, 0x0, 0x54217),
  (false, 0x839800020, 0x0, 0x542173),
  (false, 0x249240009, 0x0, 0x73214),
  (false, 0x249240009, 0x0, 0x73215)
]

def packetGroup_10 : List GatePacket := [
  (false, 0x249240009, 0x0, 0x732154),
  (false, 0x861840021, 0x0, 0x53214),
  (false, 0x861840021, 0x0, 0x53217),
  (false, 0x861840021, 0x0, 0x532174),
  (true, 0xe79000039, 0x0, 0x75431),
  (true, 0xe79000039, 0x0, 0x754312)
]

def packetGroup_11 : List GatePacket := [
  (true, 0xe40e40039, 0x0, 0x75421),
  (true, 0xe40e40039, 0x0, 0x754213),
  (true, 0xc71c40031, 0x0, 0x74321),
  (true, 0xc71c40031, 0x0, 0x743215),
  (true, 0x659640019, 0x0, 0x54321),
  (true, 0x659640019, 0x0, 0x543217)
]

def packetGroup_12 : List GatePacket := [
  (false, 0xe40039, 0x0, 0x76431),
  (false, 0xe40039, 0x0, 0x76432),
  (false, 0xe40039, 0x0, 0x764321),
  (false, 0x39000039, 0x0, 0x76421),
  (false, 0x39000039, 0x0, 0x76423),
  (false, 0x39000039, 0x0, 0x764231)
]

def packetGroup_13 : List GatePacket := [
  (false, 0x1, 0x0, 0x763241),
  (false, 0x41040039, 0x0, 0x76324),
  (false, 0x41040039, 0x0, 0x763241),
  (false, 0x10, 0x0, 0x743261),
  (false, 0x410400039, 0x0, 0x7432),
  (false, 0x410400039, 0x0, 0x74321)
]

def packetGroup_14 : List GatePacket := [
  (false, 0x410400039, 0x0, 0x74326),
  (false, 0x410400039, 0x0, 0x743261),
  (false, 0x20, 0x0, 0x643271),
  (false, 0x820800039, 0x0, 0x64321),
  (false, 0x820800039, 0x0, 0x643271),
  (false, 0x39e40000, 0x0, 0x76412)
]

def packetGroup_15 : List GatePacket := [
  (false, 0x39e40000, 0x0, 0x76413),
  (false, 0x39e40000, 0x0, 0x764132),
  (false, 0x40000, 0x0, 0x763142),
  (false, 0x41e40001, 0x0, 0x763142),
  (false, 0x400000, 0x0, 0x743162),
  (false, 0x410e40010, 0x0, 0x74316)
]

def packetGroup_16 : List GatePacket := [
  (false, 0x410e40010, 0x0, 0x743162),
  (false, 0x800000, 0x0, 0x643172),
  (false, 0x820e40020, 0x0, 0x643172),
  (false, 0x1000000, 0x0, 0x762143),
  (false, 0x79040001, 0x0, 0x76213),
  (false, 0x79040001, 0x0, 0x762143)
]

def packetGroup_17 : List GatePacket := [
  (false, 0x10000000, 0x0, 0x742163),
  (false, 0x439400010, 0x0, 0x742163),
  (false, 0x20000000, 0x0, 0x642173),
  (false, 0x839800020, 0x0, 0x64217),
  (false, 0x839800020, 0x0, 0x642173),
  (false, 0x451440011, 0x0, 0x73214)
]

def packetGroup_18 : List GatePacket := [
  (false, 0x451440011, 0x0, 0x73216),
  (false, 0x451440011, 0x0, 0x732164),
  (false, 0x861840021, 0x0, 0x63214),
  (false, 0x861840021, 0x0, 0x63217),
  (false, 0x861840021, 0x0, 0x632174),
  (false, 0xc30c00030, 0x0, 0x43216)
]

def packetGroup_19 : List GatePacket := [
  (false, 0xc30c00030, 0x0, 0x43217),
  (false, 0xc30c00030, 0x0, 0x432176),
  (true, 0xe79e40000, 0x0, 0x76432),
  (true, 0xe79e40000, 0x0, 0x764321),
  (true, 0xe79000039, 0x0, 0x76431),
  (true, 0xe79000039, 0x0, 0x764312)
]

def packetGroup_20 : List GatePacket := [
  (true, 0xe40e40039, 0x0, 0x76421),
  (true, 0xe40e40039, 0x0, 0x764213),
  (true, 0xe38e00038, 0x0, 0x76321),
  (true, 0xe38e00038, 0x0, 0x763214),
  (true, 0xa69a40029, 0x0, 0x74321),
  (true, 0xa69a40029, 0x0, 0x743216)
]

def packetGroup_21 : List GatePacket := [
  (true, 0x659640019, 0x0, 0x64321),
  (true, 0x659640019, 0x0, 0x643217),
  (false, 0xe40039, 0x0, 0x765431),
  (false, 0xe40039, 0x0, 0x765432),
  (false, 0x39000039, 0x0, 0x765421),
  (false, 0x39000039, 0x0, 0x765423)
]

def packetGroup_22 : List GatePacket := [
  (false, 0x39000039, 0x0, 0x7654231),
  (false, 0x1, 0x0, 0x765321),
  (false, 0x41040039, 0x0, 0x76532),
  (false, 0x41040039, 0x0, 0x765321),
  (false, 0x41040039, 0x0, 0x765324),
  (false, 0x8, 0x0, 0x764321)
]

def packetGroup_23 : List GatePacket := [
  (false, 0x10, 0x0, 0x754321),
  (false, 0x410400039, 0x0, 0x75432),
  (false, 0x410400039, 0x0, 0x754321),
  (false, 0x410400039, 0x0, 0x754326),
  (false, 0x20, 0x0, 0x654321),
  (false, 0x820800039, 0x0, 0x654321)
]

def packetGroup_24 : List GatePacket := [
  (false, 0x41e40001, 0x0, 0x765312),
  (false, 0x1000000, 0x0, 0x765213),
  (false, 0x79040001, 0x0, 0x765213),
  (false, 0x79040001, 0x0, 0x7652143),
  (false, 0x10000000, 0x0, 0x754213),
  (false, 0x10000000, 0x0, 0x7542163)
]

def packetGroup_25 : List GatePacket := [
  (false, 0x439400010, 0x0, 0x754213),
  (false, 0x439400010, 0x0, 0x7542163),
  (false, 0x20000000, 0x0, 0x654213),
  (false, 0x839800020, 0x0, 0x65421),
  (false, 0x839800020, 0x0, 0x654213),
  (false, 0x839800020, 0x0, 0x654217)
]

def packetGroup_26 : List GatePacket := [
  (false, 0x839800020, 0x0, 0x6542173),
  (false, 0x249240009, 0x0, 0x763214),
  (false, 0x249240009, 0x0, 0x763215),
  (false, 0x451440011, 0x0, 0x753214),
  (false, 0x451440011, 0x0, 0x753216),
  (false, 0x861840021, 0x0, 0x653214)
]

def packetGroup_27 : List GatePacket := [
  (false, 0x861840021, 0x0, 0x653217),
  (false, 0xc30c00030, 0x0, 0x543216),
  (false, 0xc30c00030, 0x0, 0x543217),
  (true, 0xe79000039, 0x0, 0x765431),
  (true, 0xe40e40039, 0x0, 0x765421),
  (true, 0xe40e40039, 0x0, 0x7654213)
]

def packetGroup_28 : List GatePacket := [
  (true, 0xc71c40031, 0x0, 0x764321),
  (true, 0xa69a40029, 0x0, 0x754321),
  (true, 0x659640019, 0x0, 0x654321)
]

def packetGroups : List (List GatePacket) := [packetGroup_0, packetGroup_1, packetGroup_2, packetGroup_3, packetGroup_4, packetGroup_5, packetGroup_6, packetGroup_7, packetGroup_8, packetGroup_9, packetGroup_10, packetGroup_11, packetGroup_12, packetGroup_13, packetGroup_14, packetGroup_15, packetGroup_16, packetGroup_17, packetGroup_18, packetGroup_19, packetGroup_20, packetGroup_21, packetGroup_22, packetGroup_23, packetGroup_24, packetGroup_25, packetGroup_26, packetGroup_27, packetGroup_28]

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

end PEqualNP.Lease125030FastLower.R5Supporte79e40039
