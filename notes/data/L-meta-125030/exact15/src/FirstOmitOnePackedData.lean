import FirstOmitOneData
import PackedFront
import RefinedRoot

namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower
def frozenInputs : List Nat := [0x1f, 0x7c0, 0x7c0000, 0x1f000000, 0x1041041, 0x2082082, 0x4104104, 0x8208208, 0x10410410]
def frozenBanks : List (Nat × List Nat) := [
  (0x1f7c07df, [0x1f, 0x7c0, 0x7c0000, 0x1f000000, 0x1040041, 0x2080082, 0x4100104, 0x8200208, 0x10400410]),
  (0x1e78079e, [0x1e, 0x780, 0x780000, 0x1e000000, 0x2080082, 0x4100104, 0x8200208, 0x10400410]),
  (0x1d74075d, [0x1d, 0x740, 0x740000, 0x1d000000, 0x1040041, 0x4100104, 0x8200208, 0x10400410]),
  (0x1b6c06db, [0x1b, 0x6c0, 0x6c0000, 0x1b000000, 0x1040041, 0x2080082, 0x8200208, 0x10400410]),
  (0x175c05d7, [0x17, 0x5c0, 0x5c0000, 0x17000000, 0x1040041, 0x2080082, 0x4100104, 0x10400410]),
  (0xf3c03cf, [0xf, 0x3c0, 0x3c0000, 0xf000000, 0x1040041, 0x2080082, 0x4100104, 0x8200208]),
  (0x1e79e79e, [0x1e, 0x780, 0x780000, 0x1e000000, 0x2082082, 0x4104104, 0x8208208, 0x10410410]),
  (0x1d75d75d, [0x1d, 0x740, 0x740000, 0x1d000000, 0x1041041, 0x4104104, 0x8208208, 0x10410410]),
  (0x1b6db6db, [0x1b, 0x6c0, 0x6c0000, 0x1b000000, 0x1041041, 0x2082082, 0x8208208, 0x10410410]),
  (0x175d75d7, [0x17, 0x5c0, 0x5c0000, 0x17000000, 0x1041041, 0x2082082, 0x4104104, 0x10410410])
]

def unpacked (input : GatePacket) : Bool × St :=
  decodePacket FirstOmitOne_inputs cell target lanes input

abbrev batchCompute (k : Nat) (p : GatePacket) : Bool :=
  let s := unpacked p
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard k s.1 s.2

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
  prove_submat_refined FirstOmitOne_valid validCuts legalSymmetries checked

def packetGroup_0 : List GatePacket := [
  (false, 0x7df, 0x8208208a1861860, 0x8765431),
  (false, 0x7df, 0x8208208a1861860, 0x8765432),
  (false, 0x7df, 0x8208208a1861860, 0x87654321),
  (false, 0x7c001f, 0x8208208a1861860, 0x8765421),
  (false, 0x7c001f, 0x8208208a1861860, 0x8765423)
]

def packetGroup_1 : List GatePacket := [
  (false, 0x7c001f, 0x8208208a1861860, 0x87654231),
  (false, 0x1f0007c0, 0x8208208a1861860, 0x8765312),
  (false, 0x1f0007c0, 0x8208208a1861860, 0x8765314),
  (false, 0x1f0007c0, 0x8208208a1861860, 0x87653142),
  (false, 0x10417c1, 0x8208208a1861860, 0x8764312)
]

def packetGroup_2 : List GatePacket := [
  (false, 0x17c1041, 0x8208208a1861860, 0x876421),
  (false, 0x17c1041, 0x8208208a1861860, 0x8764213),
  (true, 0x1f01f7df, 0x8208208a1861860, 0x8765421),
  (true, 0x1f01f7df, 0x8208208a1861860, 0x87654213),
  (true, 0x7df7df, 0x8208208a1861860, 0x8765321)
]

def packetGroup_3 : List GatePacket := [
  (true, 0x7df7df, 0x8208208a1861860, 0x87653214),
  (false, 0x7df, 0x860820862861860, 0x9765431),
  (false, 0x7df, 0x860820862861860, 0x9765432),
  (false, 0x7df, 0x860820862861860, 0x97654321),
  (false, 0x7c001f, 0x860820862861860, 0x9765421)
]

def packetGroup_4 : List GatePacket := [
  (false, 0x7c001f, 0x860820862861860, 0x9765423),
  (false, 0x7c001f, 0x860820862861860, 0x97654231),
  (false, 0x1f00001f, 0x860820862861860, 0x9765321),
  (false, 0x1f00001f, 0x860820862861860, 0x9765324),
  (false, 0x1f00001f, 0x860820862861860, 0x97653241)
]

def packetGroup_5 : List GatePacket := [
  (false, 0x410411f, 0x860820862861860, 0x965432),
  (false, 0x410411f, 0x860820862861860, 0x9654321),
  (false, 0x1041041f, 0x860820862861860, 0x765432),
  (false, 0x1041041f, 0x860820862861860, 0x7654321),
  (false, 0x1041041f, 0x860820822861860, 0x7654329)
]

def packetGroup_6 : List GatePacket := [
  (false, 0x1041041f, 0x860820822861860, 0x76543291),
  (false, 0x7c07c0, 0x860820862861860, 0x9765412),
  (false, 0x7c07c0, 0x860820862861860, 0x9765413),
  (false, 0x7c07c0, 0x860820862861860, 0x97654132),
  (false, 0x1f0007c0, 0x860820862861860, 0x9765312)
]

def packetGroup_7 : List GatePacket := [
  (false, 0x1f0007c0, 0x860820862861860, 0x9765314),
  (false, 0x1f0007c0, 0x860820862861860, 0x97653142),
  (false, 0x10417c1, 0x860820862861860, 0x9764312),
  (false, 0x104107d0, 0x860820862861860, 0x7654312),
  (false, 0x104107d0, 0x860820822861860, 0x76543192)
]

def packetGroup_8 : List GatePacket := [
  (false, 0x1f7c0000, 0x860820862861860, 0x9765213),
  (false, 0x1f7c0000, 0x860820862861860, 0x9765214),
  (false, 0x1f7c0000, 0x860820862861860, 0x97652143),
  (false, 0x47c4104, 0x860820862861860, 0x9654213),
  (false, 0x107d0410, 0x860820822861860, 0x7654219)
]

def packetGroup_9 : List GatePacket := [
  (false, 0x107d0410, 0x860820822861860, 0x76542193),
  (false, 0x1f041041, 0x860820862861860, 0x976321),
  (false, 0x1f041041, 0x860820862861860, 0x9763214),
  (false, 0x1f410410, 0x860820822861860, 0x76532194),
  (false, 0x11451451, 0x860820822861860, 0x7643219)
]

def packetGroup_10 : List GatePacket := [
  (false, 0x12492492, 0x860820822861860, 0x7543219),
  (false, 0x14514514, 0x860820822861860, 0x6543219),
  (true, 0x1f7df7c0, 0x860820862861860, 0x9765432),
  (true, 0x1f7df7c0, 0x860820862861860, 0x97654321),
  (true, 0x1f7df01f, 0x860820862861860, 0x9765431)
]

def packetGroup_11 : List GatePacket := [
  (true, 0x1f7df01f, 0x860820862861860, 0x97654312),
  (true, 0x1f01f7df, 0x860820862861860, 0x9765421),
  (true, 0x1f01f7df, 0x860820862861860, 0x97654213),
  (true, 0x7df7df, 0x860820862861860, 0x9765321),
  (true, 0x7df7df, 0x860820862861860, 0x97653214)
]

def packetGroup_12 : List GatePacket := [
  (true, 0xf3cf3cf, 0x860820822861860, 0x7654321),
  (false, 0x7df, 0x820820861861860, 0x98765431),
  (false, 0x7df, 0x820820861861860, 0x98765432),
  (false, 0x7df, 0x820820861861860, 0x987654321),
  (false, 0x7c001f, 0x820820861861860, 0x98765421)
]

def packetGroup_13 : List GatePacket := [
  (false, 0x7c001f, 0x820820861861860, 0x98765423),
  (false, 0x7c001f, 0x820820861861860, 0x987654231),
  (false, 0x104105f, 0x820820861861860, 0x98764321),
  (false, 0x10, 0x820820821861860, 0x87654321),
  (false, 0x1041041f, 0x820820861861860, 0x8765432)
]

def packetGroup_14 : List GatePacket := [
  (false, 0x1041041f, 0x820820861861860, 0x87654321),
  (false, 0x1041041f, 0x820820821861860, 0x87654329),
  (false, 0x1041041f, 0x820820821861860, 0x876543291),
  (false, 0x1f0007c0, 0x820820861861860, 0x98765312),
  (false, 0x1f0007c0, 0x820820861861860, 0x98765314)
]

def packetGroup_15 : List GatePacket := [
  (false, 0x1f0007c0, 0x820820861861860, 0x987653142),
  (false, 0x10417c1, 0x820820861861860, 0x98764312),
  (false, 0x20827c2, 0x820820861861860, 0x9875431),
  (false, 0x20827c2, 0x820820861861860, 0x98754312),
  (false, 0x400, 0x820820821861860, 0x87654312)
]

def packetGroup_16 : List GatePacket := [
  (false, 0x104107d0, 0x820820861861860, 0x87654312),
  (false, 0x104107d0, 0x820820821861860, 0x876543192),
  (false, 0x17c1041, 0x820820861861860, 0x9876421),
  (false, 0x17c1041, 0x820820861861860, 0x98764213),
  (false, 0x11451451, 0x820820821861860, 0x87643219)
]

def packetGroup_17 : List GatePacket := [
  (true, 0x1f01f7df, 0x820820861861860, 0x98765421),
  (true, 0x1f01f7df, 0x820820861861860, 0x987654213),
  (true, 0x7df7df, 0x820820861861860, 0x98765321),
  (true, 0x7df7df, 0x820820861861860, 0x987653214),
  (true, 0xf3cf3cf, 0x820820821861860, 0x87654321)
]

def packetGroups : List (List GatePacket) := [packetGroup_0, packetGroup_1, packetGroup_2, packetGroup_3, packetGroup_4, packetGroup_5, packetGroup_6, packetGroup_7, packetGroup_8, packetGroup_9, packetGroup_10, packetGroup_11, packetGroup_12, packetGroup_13, packetGroup_14, packetGroup_15, packetGroup_16, packetGroup_17]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem enumerate_exactly : packetGroups.flatten.map unpacked = first := by decide +kernel

theorem assemble (all : packetGroups.all (fun group => group.all (batchCompute 11)) = true) :
    roots.all refinedResult = true := by
  apply expandRefined permutations roles lanes cell target neg pairBits guard 9 roots labelCheck
  change first.all (fun c => !fastRefined roles lanes cell target neg pairBits guard 11 c.1 c.2) = true
  rw [← enumerate_exactly]
  apply List.all_eq_true.mpr
  intro s hm
  obtain ⟨packet, item, rfl⟩ := List.mem_map.mp hm
  obtain ⟨group, choice, element⟩ := List.mem_flatten.mp item
  rw [← constants_checked]
  exact List.all_eq_true.mp (List.all_eq_true.mp all group choice) packet element

end PEqualNP.Lease125030FastLower.FirstOmitOne
