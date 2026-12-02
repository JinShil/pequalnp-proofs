import PlainOneSplitData
namespace PEqualNP.Lease125030FastLower.PlainOne
open PEqualNP.Lease125030FastLower

def childPack_215_0 : List GatePacket := [(false, 0x10407df, 0x20820820, 0x8765431)]
def childPack_215_1 : List GatePacket := [(false, 0x10407df, 0x20820820, 0x8765432)]
def childPack_215_2 : List GatePacket := [(false, 0x10407df, 0x20820820, 0x87654321)]
def childPack_215_3 : List GatePacket := [(false, 0x17c005f, 0x20820820, 0x8765423)]
def childPack_215_4 : List GatePacket := [(false, 0x17c005f, 0x20820820, 0x87654231)]
def childPack_215_5 : List GatePacket := [(false, 0x1f04005f, 0x20820820, 0x8765324)]
def childPack_215_6 : List GatePacket := [(false, 0x1f04005f, 0x20820820, 0x87653241)]
def childPack_215_7 : List GatePacket := [(false, 0x30c00df, 0x20820820, 0x8764321)]
def childPack_215_8 : List GatePacket := [(false, 0x1f0007c0, 0x20820820, 0x8765312)]
def childPack_215_9 : List GatePacket := [(false, 0x1f0007c0, 0x20820820, 0x8765314)]
def childPack_215_10 : List GatePacket := [(false, 0x1f0007c0, 0x20820820, 0x87653142)]
def childPack_215_11 : List GatePacket := [(false, 0x20807c2, 0x20820820, 0x876431)]
def childPack_215_12 : List GatePacket := [(false, 0x20807c2, 0x20820820, 0x8764312)]
def childPack_215_13 : List GatePacket := [(false, 0x41007c4, 0x20820820, 0x8754312)]
def childPack_215_14 : List GatePacket := [(false, 0x82007c8, 0x20820820, 0x8654312)]
def childPack_215_15 : List GatePacket := [(false, 0x104007d0, 0x20820820, 0x7654312)]
def childPack_215_16 : List GatePacket := [(false, 0x1f7c0000, 0x20820820, 0x8765213)]
def childPack_215_17 : List GatePacket := [(false, 0x1f7c0000, 0x20820820, 0x8765214)]
def childPack_215_18 : List GatePacket := [(false, 0x1f7c0000, 0x20820820, 0x87652143)]
def childPack_215_19 : List GatePacket := [(false, 0x27c0082, 0x20820820, 0x8764213)]
def childPack_215_20 : List GatePacket := [(false, 0x47c0104, 0x20820820, 0x875421)]
def childPack_215_21 : List GatePacket := [(false, 0x47c0104, 0x20820820, 0x8754213)]
def childPack_215_22 : List GatePacket := [(false, 0x87c0208, 0x20820820, 0x865421)]
def childPack_215_23 : List GatePacket := [(false, 0x87c0208, 0x20820820, 0x8654213)]
def childPack_215_24 : List GatePacket := [(false, 0x107c0410, 0x20820820, 0x765421)]
def childPack_215_25 : List GatePacket := [(false, 0x107c0410, 0x20820820, 0x7654213)]
def childPack_215_26 : List GatePacket := [(false, 0x1f080082, 0x20820820, 0x8763214)]
def childPack_215_27 : List GatePacket := [(false, 0x1f100104, 0x20820820, 0x875321)]
def childPack_215_28 : List GatePacket := [(false, 0x1f100104, 0x20820820, 0x8753214)]
def childPack_215_29 : List GatePacket := [(false, 0x1f200208, 0x20820820, 0x865321)]
def childPack_215_30 : List GatePacket := [(false, 0x1f200208, 0x20820820, 0x8653214)]
def childPack_215_31 : List GatePacket := [(false, 0x1f400410, 0x20820820, 0x765321)]
def childPack_215_32 : List GatePacket := [(false, 0x1f400410, 0x20820820, 0x7653214)]
def childPack_215_33 : List GatePacket := [(true, 0x1e780780, 0x20820820, 0x8765432)]
def childPack_215_34 : List GatePacket := [(true, 0x1e780780, 0x20820820, 0x87654321)]
def childPack_215_35 : List GatePacket := [(true, 0x1f7c001f, 0x20820820, 0x8765431)]
def childPack_215_36 : List GatePacket := [(true, 0x1f7c001f, 0x20820820, 0x87654312)]
def childPack_215_37 : List GatePacket := [(true, 0x1f0007df, 0x20820820, 0x8765421)]
def childPack_215_38 : List GatePacket := [(true, 0x1f0007df, 0x20820820, 0x87654213)]

def restore_215 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_215.2.ws cell target lanes ticket

def childGroups_215 : List (List GatePacket) := [childPack_215_0, childPack_215_1, childPack_215_2, childPack_215_3, childPack_215_4, childPack_215_5, childPack_215_6, childPack_215_7, childPack_215_8, childPack_215_9, childPack_215_10, childPack_215_11, childPack_215_12, childPack_215_13, childPack_215_14, childPack_215_15, childPack_215_16, childPack_215_17, childPack_215_18, childPack_215_19, childPack_215_20, childPack_215_21, childPack_215_22, childPack_215_23, childPack_215_24, childPack_215_25, childPack_215_26, childPack_215_27, childPack_215_28, childPack_215_29, childPack_215_30, childPack_215_31, childPack_215_32, childPack_215_33, childPack_215_34, childPack_215_35, childPack_215_36, childPack_215_37, childPack_215_38]

def childReject_215 (ticket : GatePacket) : Bool :=
  let s := restore_215 ticket
  !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_215 : childGroups_215.flatten.map restore_215 = restart_215 := by decide +kernel


end PEqualNP.Lease125030FastLower.PlainOne
