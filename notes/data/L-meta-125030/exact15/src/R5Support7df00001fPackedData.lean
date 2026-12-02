import R5Support7df00001fData
import PackedFront
import RefinedRoot

namespace PEqualNP.Lease125030FastLower.R5Support7df00001f
open PEqualNP.Lease125030FastLower
def frozenInputs : List Nat := [0x1f, 0x1f000000, 0x41000001, 0x82000002, 0x104000004, 0x208000008, 0x410000010]
def frozenBanks : List (Nat × List Nat) := [
  (0x3cf00000f, [0xf, 0xf000000, 0x41000001, 0x82000002, 0x104000004, 0x208000008])
]

def unpacked (input : GatePacket) : Bool × St :=
  decodePacket R5Support7df00001f_inputs cell target lanes input

abbrev batchCompute (k : Nat) (p : GatePacket) : Bool :=
  let s := unpacked p
  !runRefined frozenInputs frozenBanks lanes 7 8 cell target neg pairBits guard k s.1 s.2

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
  prove_submat_refined R5Support7df00001f_valid validCuts legalSymmetries checked

def packetGroup_0 : List GatePacket := [
  (false, 0x1f00001f, 0x20, 0x65431),
  (false, 0x1f00001f, 0x20, 0x65432),
  (false, 0x1f00001f, 0x20, 0x654321),
  (false, 0x1, 0x20, 0x654231),
  (false, 0x4100001f, 0x20, 0x65423),
  (false, 0x4100001f, 0x20, 0x654231)
]

def packetGroup_1 : List GatePacket := [
  (false, 0x2, 0x20, 0x65321),
  (false, 0x2, 0x20, 0x653241),
  (false, 0x8200001f, 0x20, 0x653241),
  (false, 0x4, 0x20, 0x643251),
  (false, 0x10400001f, 0x20, 0x64321),
  (false, 0x10400001f, 0x20, 0x643251)
]

def packetGroup_2 : List GatePacket := [
  (false, 0x8, 0x20, 0x543261),
  (false, 0x20800001f, 0x20, 0x54321),
  (false, 0x20800001f, 0x20, 0x543261),
  (false, 0x1000000, 0x20, 0x654132),
  (false, 0x5f000001, 0x20, 0x654132),
  (false, 0x2000000, 0x20, 0x653142)
]

def packetGroup_3 : List GatePacket := [
  (false, 0x9f000002, 0x20, 0x65312),
  (false, 0x9f000002, 0x20, 0x653142),
  (false, 0x4000000, 0x20, 0x643152),
  (false, 0x11f000004, 0x20, 0x6431),
  (false, 0x11f000004, 0x20, 0x64312),
  (false, 0x11f000004, 0x20, 0x64315)
]

def packetGroup_4 : List GatePacket := [
  (false, 0x11f000004, 0x20, 0x643152),
  (false, 0x8000000, 0x20, 0x543162),
  (false, 0x21f000008, 0x20, 0x543162),
  (false, 0xc3000003, 0x20, 0x65213),
  (false, 0xc3000003, 0x20, 0x65214),
  (false, 0xc3000003, 0x20, 0x652143)
]

def packetGroup_5 : List GatePacket := [
  (false, 0x145000005, 0x20, 0x64213),
  (false, 0x145000005, 0x20, 0x64215),
  (false, 0x145000005, 0x20, 0x642153),
  (false, 0x249000009, 0x20, 0x54213),
  (false, 0x249000009, 0x20, 0x54216),
  (false, 0x249000009, 0x20, 0x542163)
]

def packetGroup_6 : List GatePacket := [
  (false, 0x186000006, 0x20, 0x63214),
  (false, 0x186000006, 0x20, 0x63215),
  (false, 0x186000006, 0x20, 0x632154),
  (false, 0x28a00000a, 0x20, 0x53214),
  (false, 0x28a00000a, 0x20, 0x53216),
  (false, 0x28a00000a, 0x20, 0x532164)
]

def packetGroup_7 : List GatePacket := [
  (false, 0x30c00000c, 0x20, 0x43215),
  (false, 0x30c00000c, 0x20, 0x43216),
  (false, 0x30c00000c, 0x20, 0x432165),
  (true, 0x7df000000, 0x20, 0x65432),
  (true, 0x7df000000, 0x20, 0x654321),
  (true, 0x7c000001f, 0x20, 0x65431)
]

def packetGroup_8 : List GatePacket := [
  (true, 0x7c000001f, 0x20, 0x654312),
  (true, 0x79e00001e, 0x20, 0x65421),
  (true, 0x79e00001e, 0x20, 0x654213),
  (true, 0x75d00001d, 0x20, 0x65321),
  (true, 0x75d00001d, 0x20, 0x653214),
  (true, 0x6db00001b, 0x20, 0x64321)
]

def packetGroup_9 : List GatePacket := [
  (true, 0x6db00001b, 0x20, 0x643215),
  (true, 0x5d7000017, 0x20, 0x54321),
  (true, 0x5d7000017, 0x20, 0x543216)
]

def packetGroups : List (List GatePacket) := [packetGroup_0, packetGroup_1, packetGroup_2, packetGroup_3, packetGroup_4, packetGroup_5, packetGroup_6, packetGroup_7, packetGroup_8, packetGroup_9]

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

end PEqualNP.Lease125030FastLower.R5Support7df00001f
