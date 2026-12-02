import FirstOmitOneSplitData
namespace PEqualNP.Lease125030FastLower.FirstOmitOne
open PEqualNP.Lease125030FastLower

def childPack_2_0 : List GatePacket := [(false, 0x7c07df, 0x8208208a1861860, 0x9876532), (false, 0x7c07df, 0x8208208a1861860, 0x98765321)]
def childPack_2_2 : List GatePacket := [(false, 0x7c07df, 0x8208208a1861860, 0x98765324), (false, 0x1f0007df, 0x8208208a1861860, 0x9876432)]
def childPack_2_4 : List GatePacket := [(false, 0x1f0007df, 0x8208208a1861860, 0x98764321), (false, 0x1f0007df, 0x8208208a1861860, 0x98764325)]
def childPack_2_6 : List GatePacket := [(false, 0x82087df, 0x8208208a1861860, 0x8765432), (false, 0x82087df, 0x8208208a1861860, 0x87654321)]
def childPack_2_8 : List GatePacket := [(false, 0x7c001f, 0x8208208a1861860, 0x9876531), (false, 0x7c001f, 0x8208208a1861860, 0x98765312)]
def childPack_2_10 : List GatePacket := [(false, 0x7c001f, 0x8208208a1861860, 0x98765314), (false, 0x1f00001f, 0x8208208a1861860, 0x9876431)]
def childPack_2_12 : List GatePacket := [(false, 0x1f00001f, 0x8208208a1861860, 0x98764312), (false, 0x1f00001f, 0x8208208a1861860, 0x98764315)]
def childPack_2_14 : List GatePacket := [(false, 0x410411f, 0x8208208a1861860, 0x9765431), (false, 0x410411f, 0x8208208a1861860, 0x97654312)]
def childPack_2_16 : List GatePacket := [(false, 0x820821f, 0x8208208a1861860, 0x8765431), (false, 0x820821f, 0x8208208a1861860, 0x87654312)]
def childPack_2_18 : List GatePacket := [(false, 0x7c07c0, 0x8208208a1861860, 0x9876521), (false, 0x7c07c0, 0x8208208a1861860, 0x98765213)]
def childPack_2_20 : List GatePacket := [(false, 0x7c07c0, 0x8208208a1861860, 0x98765214), (false, 0x1f0007c0, 0x8208208a1861860, 0x9876421)]
def childPack_2_22 : List GatePacket := [(false, 0x1f0007c0, 0x8208208a1861860, 0x98764213), (false, 0x1f0007c0, 0x8208208a1861860, 0x98764215)]
def childPack_2_24 : List GatePacket := [(false, 0x10417c1, 0x8208208a1861860, 0x9875421), (false, 0x10417c1, 0x8208208a1861860, 0x98754213)]
def childPack_2_26 : List GatePacket := [(false, 0x82087c8, 0x8208208a1861860, 0x8765421), (false, 0x82087c8, 0x8208208a1861860, 0x87654213)]
def childPack_2_28 : List GatePacket := [(false, 0x1f7c0000, 0x8208208a1861860, 0x98763214), (false, 0x1f7c0000, 0x8208208a1861860, 0x98763215)]
def childPack_2_30 : List GatePacket := [(false, 0x17c1041, 0x8208208a1861860, 0x9875321), (false, 0x17c1041, 0x8208208a1861860, 0x98753214)]
def childPack_2_32 : List GatePacket := [(false, 0x27c2082, 0x8208208a1861860, 0x9865321), (false, 0x27c2082, 0x8208208a1861860, 0x98653214)]
def childPack_2_34 : List GatePacket := [(false, 0x1f082082, 0x8208208a1861860, 0x98643215), (false, 0x1f104104, 0x8208208a1861860, 0x97643215)]
def childPack_2_36 : List GatePacket := [(true, 0x1f7df000, 0x8208208a1861860, 0x98765432), (true, 0x1f7df7c0, 0x8208208a1861860, 0x98765431)]
def childPack_2_38 : List GatePacket := [(true, 0x1f7df01f, 0x8208208a1861860, 0x98765421), (true, 0x1f01f7df, 0x8208208a1861860, 0x98765321)]
def childPack_2_40 : List GatePacket := [(true, 0x7df7df, 0x8208208a1861860, 0x98764321)]

def restore_2 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_2.2.ws cell target lanes ticket

def childGroups_2 : List (List GatePacket) := [childPack_2_0, childPack_2_2, childPack_2_4, childPack_2_6, childPack_2_8, childPack_2_10, childPack_2_12, childPack_2_14, childPack_2_16, childPack_2_18, childPack_2_20, childPack_2_22, childPack_2_24, childPack_2_26, childPack_2_28, childPack_2_30, childPack_2_32, childPack_2_34, childPack_2_36, childPack_2_38, childPack_2_40]

def childReject_2 (ticket : GatePacket) : Bool :=
  let s := restore_2 ticket
  !runRefined frozenInputs frozenBanks lanes 15 10 cell target neg pairBits guard 10 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_2 : childGroups_2.flatten.map restore_2 = restart_2 := by decide +kernel


end PEqualNP.Lease125030FastLower.FirstOmitOne
