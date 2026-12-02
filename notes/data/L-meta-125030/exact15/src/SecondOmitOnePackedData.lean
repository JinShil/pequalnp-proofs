import SecondOmitOneData
import PackedFront
import RefinedRoot

namespace PEqualNP.Lease125030FastLower.SecondOmitOne
open PEqualNP.Lease125030FastLower
def frozenInputs : List Nat := [0x3f, 0xfc0000, 0x3f000000, 0x41040001, 0x82080002, 0x104100004, 0x208200008, 0x410400010, 0x820800020]
def frozenBanks : List (Nat × List Nat) := [
  (0xefbec003b, [0x3b, 0xec0000, 0x3b000000, 0x41040001, 0x82080002, 0x208200008, 0x410400010, 0x820800020]),
  (0xdf7dc0037, [0x37, 0xdc0000, 0x37000000, 0x41040001, 0x82080002, 0x104100004, 0x410400010, 0x820800020]),
  (0xbefbc002f, [0x2f, 0xbc0000, 0x2f000000, 0x41040001, 0x82080002, 0x104100004, 0x208200008, 0x820800020]),
  (0x7df7c001f, [0x1f, 0x7c0000, 0x1f000000, 0x41040001, 0x82080002, 0x104100004, 0x208200008, 0x410400010]),
  (0xebae8003a, [0x3a, 0xe80000, 0x3a000000, 0x82080002, 0x208200008, 0x410400010, 0x820800020]),
  (0xe79e40039, [0x39, 0xe40000, 0x39000000, 0x41040001, 0x208200008, 0x410400010, 0x820800020]),
  (0xaebac002b, [0x2b, 0xac0000, 0x2b000000, 0x41040001, 0x82080002, 0x208200008, 0x820800020]),
  (0x6db6c001b, [0x1b, 0x6c0000, 0x1b000000, 0x41040001, 0x82080002, 0x208200008, 0x410400010]),
  (0x3cf3c000f, [0xf, 0x3c0000, 0xf000000, 0x41040001, 0x82080002, 0x104100004, 0x208200008]),
  (0xefb00003b, [0x3b, 0x3b000000, 0x41000001, 0x82000002, 0x208000008, 0x410000010, 0x820000020]),
  (0x7df00001f, [0x1f, 0x1f000000, 0x41000001, 0x82000002, 0x104000004, 0x208000008, 0x410000010]),
  (0xaeb00002b, [0x2b, 0x2b000000, 0x41000001, 0x82000002, 0x208000008, 0x820000020]),
  (0x3cf00000f, [0xf, 0xf000000, 0x41000001, 0x82000002, 0x104000004, 0x208000008]),
  (0xaeba40029, [0x29, 0xa40000, 0x2b000000, 0x41040001, 0x82000000, 0x208200008, 0x820800020]),
  (0x8eba4002b, [0x2b, 0xa40000, 0x2b000000, 0x41040001, 0x82000002, 0x8200008, 0x820800020])
]

def unpacked (input : GatePacket) : Bool × St :=
  decodePacket SecondOmitOne_inputs cell target lanes input

abbrev batchCompute (k : Nat) (p : GatePacket) : Bool :=
  let s := unpacked p
  !runRefined frozenInputs frozenBanks lanes 12 12 cell target neg pairBits guard k s.1 s.2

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
  prove_submat_refined SecondOmitOne_valid validCuts legalSymmetries checked

def packetGroup_0 : List GatePacket := [
  (false, 0xfc003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765431),
  (false, 0x3f00003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765421),
  (false, 0x3f00003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765423),
  (false, 0x3f00003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x87654231),
  (false, 0x10410003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8754321)
]

def packetGroup_1 : List GatePacket := [
  (false, 0x20820003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8654321),
  (false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x765432),
  (false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x7654321),
  (false, 0x3ffc0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765413),
  (false, 0x82fc0002, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x876431)
]

def packetGroup_2 : List GatePacket := [
  (false, 0x410fc0010, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x765431),
  (false, 0xbf080002, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8764213),
  (false, 0x13f100004, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x875421),
  (false, 0x13f100004, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8754213),
  (false, 0x43f400010, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x7654213)
]

def packetGroup_3 : List GatePacket := [
  (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765432),
  (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x87654321),
  (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x8765421),
  (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186182 64) 0x1821860820860820), 0x87654213),
  (false, 0xfc003f, (Nat.lor (Nat.shiftLeft 0x228a186 64) 0x821821820821820), 0x9765431)
]

def packetGroup_4 : List GatePacket := [
  (false, 0x3f00003f, (Nat.lor (Nat.shiftLeft 0x228a186 64) 0x821821820821820), 0x9765421),
  (false, 0x3f00003f, (Nat.lor (Nat.shiftLeft 0x228a186 64) 0x821821820821820), 0x9765423),
  (false, 0x3f00003f, (Nat.lor (Nat.shiftLeft 0x228a186 64) 0x821821820821820), 0x97654231),
  (false, 0x10410003f, (Nat.lor (Nat.shiftLeft 0x228a186 64) 0x821821820821820), 0x9754321),
  (false, 0x20820003f, (Nat.lor (Nat.shiftLeft 0x228a186 64) 0x821821820821820), 0x9654321)
]

def packetGroup_5 : List GatePacket := [
  (false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x228a186 64) 0x821821820821820), 0x7654321),
  (false, 0x3ffc0000, (Nat.lor (Nat.shiftLeft 0x228a186 64) 0x821821820821820), 0x9765413),
  (false, 0x82fc0002, (Nat.lor (Nat.shiftLeft 0x228a186 64) 0x821821820821820), 0x976431),
  (false, 0xbf080002, (Nat.lor (Nat.shiftLeft 0x228a186 64) 0x821821820821820), 0x9764213),
  (false, 0x13f100004, (Nat.lor (Nat.shiftLeft 0x228a186 64) 0x821821820821820), 0x975421)
]

def packetGroup_6 : List GatePacket := [
  (false, 0x13f100004, (Nat.lor (Nat.shiftLeft 0x228a186 64) 0x821821820821820), 0x9754213),
  (false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x228a186 64) 0x821821820821820), 0x765421),
  (false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x228a186 64) 0x821821820821820), 0x7654213),
  (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x228a186 64) 0x821821820821820), 0x9765432),
  (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x228a186 64) 0x821821820821820), 0x97654321)
]

def packetGroup_7 : List GatePacket := [
  (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x228a186 64) 0x821821820821820), 0x9765421),
  (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x228a186 64) 0x821821820821820), 0x97654213),
  (false, 0xfc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820860), 0x9865431),
  (false, 0x3f00003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820860), 0x9865421),
  (false, 0x3f00003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820860), 0x9865423)
]

def packetGroup_8 : List GatePacket := [
  (false, 0x3f00003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820860), 0x98654231),
  (false, 0x10410003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820860), 0x9854321),
  (false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820860), 0x965432),
  (false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820860), 0x9654321),
  (false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820860), 0x8654321)
]

def packetGroup_9 : List GatePacket := [
  (false, 0x3ffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820860), 0x9865413),
  (false, 0x104fc0004, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820860), 0x985431),
  (false, 0x7f040001, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820860), 0x9865213),
  (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820860), 0x9865432),
  (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820860), 0x98654321)
]

def packetGroup_10 : List GatePacket := [
  (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820860), 0x9865421),
  (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820860), 0x98654213),
  (false, 0xfc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x9875431),
  (false, 0x3f00003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x9875421),
  (false, 0x3f00003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x9875423)
]

def packetGroup_11 : List GatePacket := [
  (false, 0x3f00003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x98754231),
  (false, 0x4104003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x9875324),
  (false, 0x4104003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x98753241),
  (false, 0x8208003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x98743251),
  (false, 0x20820003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x9854321)
]

def packetGroup_12 : List GatePacket := [
  (false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x975432),
  (false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x9754321),
  (false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x8754321),
  (false, 0x3ffc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x9875413),
  (false, 0x82fc0002, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x9874315)
]

def packetGroup_13 : List GatePacket := [
  (false, 0x208fc0008, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x985431),
  (false, 0x7f040001, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x98752143),
  (false, 0xbf080002, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x9874213),
  (false, 0xbf080002, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x98742153),
  (false, 0x43f400010, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x9754213)
]

def packetGroup_14 : List GatePacket := [
  (false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x875421),
  (false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x8754213),
  (false, 0xc30c0003, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x9873214),
  (false, 0xc30c0003, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x9873215),
  (false, 0xc30c0003, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861820820821), 0x98732154)
]

def packetGroup_15 : List GatePacket := [
  (false, 0x249240009, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x9853214),
  (false, 0x451440011, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x9753214),
  (false, 0x861840021, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x8753214),
  (false, 0x28a28000a, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x9843215),
  (false, 0x492480012, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x9743215)
]

def packetGroup_16 : List GatePacket := [
  (false, 0x8a2880022, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x8743215),
  (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x9875432),
  (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x98754321),
  (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x9875421),
  (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861861820821), 0x98754213)
]

def packetGroup_17 : List GatePacket := [
  (true, 0xfbef8003e, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861860820821), 0x9875321),
  (true, 0xf7df4003d, (Nat.lor (Nat.shiftLeft 0x228a086 64) 0x860861821820821), 0x9874321),
  (false, 0xfc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820860820820), 0x9876431),
  (false, 0x3f00003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820860820820), 0x9876421),
  (false, 0x3f00003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820860820820), 0x9876423)
]

def packetGroup_18 : List GatePacket := [
  (false, 0x3f00003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820860820820), 0x98764231),
  (false, 0x4104003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820860820820), 0x987632),
  (false, 0x4104003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820860820820), 0x9876321),
  (false, 0x3ffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820860820820), 0x9876413),
  (false, 0x410fc0010, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820860820820), 0x976431)
]

def packetGroup_19 : List GatePacket := [
  (false, 0x13f100004, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820860820820), 0x987421),
  (false, 0x13f100004, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820860820820), 0x9874213),
  (false, 0x43f400010, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820860820820), 0x9764213),
  (false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820860820820), 0x876421),
  (false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820860820820), 0x8764213)
]

def packetGroup_20 : List GatePacket := [
  (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820860820820), 0x9876432),
  (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820860820820), 0x98764321),
  (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820860820820), 0x9876421),
  (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820860820820), 0x98764213),
  (false, 0xfc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820821820820), 0x9876531)
]

def packetGroup_21 : List GatePacket := [
  (false, 0x3f00003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820821820820), 0x9876521),
  (false, 0x3f00003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820821820820), 0x9876523),
  (false, 0x3f00003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820821820820), 0x98765231),
  (false, 0x8208003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820821820820), 0x9876321),
  (false, 0x3ffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820821820820), 0x9876513)
]

def packetGroup_22 : List GatePacket := [
  (false, 0x82fc0002, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820821820820), 0x987631),
  (false, 0x410fc0010, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820821820820), 0x976531),
  (false, 0x23f200008, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820821820820), 0x9865213),
  (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820821820820), 0x9876532),
  (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820821820820), 0x98765321)
]

def packetGroup_23 : List GatePacket := [
  (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820821820820), 0x9876521),
  (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820821820820), 0x98765213),
  (false, 0xfc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765431),
  (false, 0x3f00003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765421),
  (false, 0x3f00003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765423)
]

def packetGroup_24 : List GatePacket := [
  (false, 0x3f00003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x987654231),
  (false, 0x4104003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9876532),
  (false, 0x4104003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765321),
  (false, 0x8208003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98764321),
  (false, 0x10410003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98754321)
]

def packetGroup_25 : List GatePacket := [
  (false, 0x20820003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98654321),
  (false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9765432),
  (false, 0x41040003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x97654321),
  (false, 0x82080003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654321),
  (false, 0x3ffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765413)
]

def packetGroup_26 : List GatePacket := [
  (false, 0x82fc0002, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9876431),
  (false, 0x104fc0004, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9875431),
  (false, 0x208fc0008, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9865431),
  (false, 0x410fc0010, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9765431),
  (false, 0x7f040001, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765213)
]

def packetGroup_27 : List GatePacket := [
  (false, 0xbf080002, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98764213),
  (false, 0x13f100004, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x9875421),
  (false, 0x13f100004, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98754213),
  (false, 0x23f200008, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98654213),
  (false, 0x43f400010, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x97654213)
]

def packetGroup_28 : List GatePacket := [
  (false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x8765421),
  (false, 0x83f800020, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x87654213),
  (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765432),
  (true, 0xffffc0000, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x987654321),
  (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x98765421)
]

def packetGroup_29 : List GatePacket := [
  (true, 0xfc0fc003f, (Nat.lor (Nat.shiftLeft 0x2186082 64) 0x820820820820820), 0x987654213)
]

def packetGroups : List (List GatePacket) := [packetGroup_0, packetGroup_1, packetGroup_2, packetGroup_3, packetGroup_4, packetGroup_5, packetGroup_6, packetGroup_7, packetGroup_8, packetGroup_9, packetGroup_10, packetGroup_11, packetGroup_12, packetGroup_13, packetGroup_14, packetGroup_15, packetGroup_16, packetGroup_17, packetGroup_18, packetGroup_19, packetGroup_20, packetGroup_21, packetGroup_22, packetGroup_23, packetGroup_24, packetGroup_25, packetGroup_26, packetGroup_27, packetGroup_28, packetGroup_29]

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

end PEqualNP.Lease125030FastLower.SecondOmitOne
