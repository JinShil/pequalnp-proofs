import PlainOneSplitData
namespace PEqualNP.Lease125030FastLower.PlainOne
open PEqualNP.Lease125030FastLower

def childPack_222_0 : List GatePacket := [(false, 0x10407df, 0x20820820, 0x8765431)]
def childPack_222_1 : List GatePacket := [(false, 0x10407df, 0x20820820, 0x8765432)]
def childPack_222_2 : List GatePacket := [(false, 0x10407df, 0x20820820, 0x87654321)]
def childPack_222_3 : List GatePacket := [(false, 0x17c07c1, 0x20820820, 0x8765423)]
def childPack_222_4 : List GatePacket := [(false, 0x17c07c1, 0x20820820, 0x87654231)]
def childPack_222_5 : List GatePacket := [(false, 0x1f0407c1, 0x20820820, 0x8765324)]
def childPack_222_6 : List GatePacket := [(false, 0x1f0407c1, 0x20820820, 0x87653241)]
def childPack_222_7 : List GatePacket := [(false, 0x92407c9, 0x20820820, 0x8654321)]
def childPack_222_8 : List GatePacket := [(false, 0x114407d1, 0x20820820, 0x7654321)]
def childPack_222_9 : List GatePacket := [(false, 0x1f00001f, 0x20820820, 0x8765312)]
def childPack_222_10 : List GatePacket := [(false, 0x1f00001f, 0x20820820, 0x8765314)]
def childPack_222_11 : List GatePacket := [(false, 0x1f00001f, 0x20820820, 0x87653142)]
def childPack_222_12 : List GatePacket := [(false, 0x208009f, 0x20820820, 0x8764312)]
def childPack_222_13 : List GatePacket := [(false, 0x410011f, 0x20820820, 0x8754312)]
def childPack_222_14 : List GatePacket := [(false, 0x820021f, 0x20820820, 0x865431)]
def childPack_222_15 : List GatePacket := [(false, 0x820021f, 0x20820820, 0x8654312)]
def childPack_222_16 : List GatePacket := [(false, 0x1040041f, 0x20820820, 0x765431)]
def childPack_222_17 : List GatePacket := [(false, 0x1040041f, 0x20820820, 0x7654312)]
def childPack_222_18 : List GatePacket := [(false, 0x1f7c0000, 0x20820820, 0x8765213)]
def childPack_222_19 : List GatePacket := [(false, 0x1f7c0000, 0x20820820, 0x8765214)]
def childPack_222_20 : List GatePacket := [(false, 0x1f7c0000, 0x20820820, 0x87652143)]
def childPack_222_21 : List GatePacket := [(false, 0x27c0082, 0x20820820, 0x876421)]
def childPack_222_22 : List GatePacket := [(false, 0x27c0082, 0x20820820, 0x8764213)]
def childPack_222_23 : List GatePacket := [(false, 0x47c0104, 0x20820820, 0x875421)]
def childPack_222_24 : List GatePacket := [(false, 0x47c0104, 0x20820820, 0x8754213)]
def childPack_222_25 : List GatePacket := [(false, 0x87c0208, 0x20820820, 0x8654213)]
def childPack_222_26 : List GatePacket := [(false, 0x107c0410, 0x20820820, 0x7654213)]
def childPack_222_27 : List GatePacket := [(false, 0x1f080082, 0x20820820, 0x876321)]
def childPack_222_28 : List GatePacket := [(false, 0x1f080082, 0x20820820, 0x8763214)]
def childPack_222_29 : List GatePacket := [(false, 0x1f100104, 0x20820820, 0x875321)]
def childPack_222_30 : List GatePacket := [(false, 0x1f100104, 0x20820820, 0x8753214)]
def childPack_222_31 : List GatePacket := [(false, 0x1f200208, 0x20820820, 0x8653214)]
def childPack_222_32 : List GatePacket := [(false, 0x1f400410, 0x20820820, 0x7653214)]
def childPack_222_33 : List GatePacket := [(true, 0x1e78001e, 0x20820820, 0x8765432)]
def childPack_222_34 : List GatePacket := [(true, 0x1e78001e, 0x20820820, 0x87654321)]
def childPack_222_35 : List GatePacket := [(true, 0x1f7c07c0, 0x20820820, 0x8765431)]
def childPack_222_36 : List GatePacket := [(true, 0x1f7c07c0, 0x20820820, 0x87654312)]
def childPack_222_37 : List GatePacket := [(true, 0x1f0007df, 0x20820820, 0x8765421)]
def childPack_222_38 : List GatePacket := [(true, 0x1f0007df, 0x20820820, 0x87654213)]

def restore_222 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_222.2.ws cell target lanes ticket

def childGroups_222 : List (List GatePacket) := [childPack_222_0, childPack_222_1, childPack_222_2, childPack_222_3, childPack_222_4, childPack_222_5, childPack_222_6, childPack_222_7, childPack_222_8, childPack_222_9, childPack_222_10, childPack_222_11, childPack_222_12, childPack_222_13, childPack_222_14, childPack_222_15, childPack_222_16, childPack_222_17, childPack_222_18, childPack_222_19, childPack_222_20, childPack_222_21, childPack_222_22, childPack_222_23, childPack_222_24, childPack_222_25, childPack_222_26, childPack_222_27, childPack_222_28, childPack_222_29, childPack_222_30, childPack_222_31, childPack_222_32, childPack_222_33, childPack_222_34, childPack_222_35, childPack_222_36, childPack_222_37, childPack_222_38]

def childReject_222 (ticket : GatePacket) : Bool :=
  let s := restore_222 ticket
  !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_222 : childGroups_222.flatten.map restore_222 = restart_222 := by decide +kernel


end PEqualNP.Lease125030FastLower.PlainOne
