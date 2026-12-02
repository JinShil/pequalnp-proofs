import PlainOneSplitData
namespace PEqualNP.Lease125030FastLower.PlainOne
open PEqualNP.Lease125030FastLower

def childPack_223_0 : List GatePacket := [(false, 0x10407df, 0x20820820, 0x9876542)]
def childPack_223_1 : List GatePacket := [(false, 0x10407df, 0x20820820, 0x98765421)]
def childPack_223_2 : List GatePacket := [(false, 0x10407df, 0x20820820, 0x98765423)]
def childPack_223_3 : List GatePacket := [(false, 0x10407df, 0x20820820, 0x987654231)]
def childPack_223_4 : List GatePacket := [(false, 0x17c07c1, 0x20820820, 0x9876532)]
def childPack_223_5 : List GatePacket := [(false, 0x17c07c1, 0x20820820, 0x98765321)]
def childPack_223_6 : List GatePacket := [(false, 0x17c07c1, 0x20820820, 0x987653241)]
def childPack_223_7 : List GatePacket := [(false, 0x1f0407c1, 0x20820820, 0x9876432)]
def childPack_223_8 : List GatePacket := [(false, 0x1f0407c1, 0x20820820, 0x98764321)]
def childPack_223_9 : List GatePacket := [(false, 0x1f0407c1, 0x20820820, 0x987643251)]
def childPack_223_10 : List GatePacket := [(false, 0x1f0007c0, 0x20820820, 0x98764312)]
def childPack_223_11 : List GatePacket := [(false, 0x1f0007c0, 0x20820820, 0x98764315)]
def childPack_223_12 : List GatePacket := [(false, 0x1f0007c0, 0x20820820, 0x987643152)]
def childPack_223_13 : List GatePacket := [(false, 0x82007c8, 0x20820820, 0x9765431)]
def childPack_223_14 : List GatePacket := [(false, 0x82007c8, 0x20820820, 0x97654312)]
def childPack_223_15 : List GatePacket := [(false, 0x104007d0, 0x20820820, 0x8765431)]
def childPack_223_16 : List GatePacket := [(false, 0x104007d0, 0x20820820, 0x87654312)]
def childPack_223_17 : List GatePacket := [(false, 0x1f00001f, 0x20820820, 0x987642153)]
def childPack_223_18 : List GatePacket := [(false, 0x208009f, 0x20820820, 0x9875421)]
def childPack_223_19 : List GatePacket := [(false, 0x208009f, 0x20820820, 0x98754213)]
def childPack_223_20 : List GatePacket := [(false, 0x410011f, 0x20820820, 0x9865421)]
def childPack_223_21 : List GatePacket := [(false, 0x820021f, 0x20820820, 0x9765421)]
def childPack_223_22 : List GatePacket := [(false, 0x1040041f, 0x20820820, 0x8765421)]
def childPack_223_23 : List GatePacket := [(false, 0x1f7c0000, 0x20820820, 0x987632154)]
def childPack_223_24 : List GatePacket := [(false, 0x27c0082, 0x20820820, 0x9875321)]
def childPack_223_25 : List GatePacket := [(false, 0x47c0104, 0x20820820, 0x9865321)]
def childPack_223_26 : List GatePacket := [(false, 0x47c0104, 0x20820820, 0x98653214)]
def childPack_223_27 : List GatePacket := [(false, 0x87c0208, 0x20820820, 0x9765321)]
def childPack_223_28 : List GatePacket := [(false, 0x87c0208, 0x20820820, 0x97653214)]
def childPack_223_29 : List GatePacket := [(false, 0x107c0410, 0x20820820, 0x8765321)]
def childPack_223_30 : List GatePacket := [(false, 0x1f080082, 0x20820820, 0x9874321)]
def childPack_223_31 : List GatePacket := [(false, 0x1f080082, 0x20820820, 0x98743215)]
def childPack_223_32 : List GatePacket := [(false, 0x1f100104, 0x20820820, 0x9864321)]
def childPack_223_33 : List GatePacket := [(false, 0x1f100104, 0x20820820, 0x98643215)]
def childPack_223_34 : List GatePacket := [(false, 0x1f200208, 0x20820820, 0x9764321)]
def childPack_223_35 : List GatePacket := [(false, 0x1f400410, 0x20820820, 0x8764321)]
def childPack_223_36 : List GatePacket := [(false, 0x1f400410, 0x20820820, 0x87643215)]
def childPack_223_37 : List GatePacket := [(true, 0x1e78001e, 0x20820820, 0x98765432)]
def childPack_223_38 : List GatePacket := [(true, 0x1e78001e, 0x20820820, 0x987654321)]
def childPack_223_39 : List GatePacket := [(true, 0x1f7c001f, 0x20820820, 0x98765431)]
def childPack_223_40 : List GatePacket := [(true, 0x1f7c001f, 0x20820820, 0x987654312)]
def childPack_223_41 : List GatePacket := [(true, 0x1f7c07c0, 0x20820820, 0x98765421)]
def childPack_223_42 : List GatePacket := [(true, 0x1f7c07c0, 0x20820820, 0x987654213)]
def childPack_223_43 : List GatePacket := [(true, 0x1f0007df, 0x20820820, 0x98765321)]
def childPack_223_44 : List GatePacket := [(true, 0x1f0007df, 0x20820820, 0x987653214)]

def restore_223 (ticket : GatePacket) : Bool × St :=
  decodePacket stalledParent_223.2.ws cell target lanes ticket

def childGroups_223 : List (List GatePacket) := [childPack_223_0, childPack_223_1, childPack_223_2, childPack_223_3, childPack_223_4, childPack_223_5, childPack_223_6, childPack_223_7, childPack_223_8, childPack_223_9, childPack_223_10, childPack_223_11, childPack_223_12, childPack_223_13, childPack_223_14, childPack_223_15, childPack_223_16, childPack_223_17, childPack_223_18, childPack_223_19, childPack_223_20, childPack_223_21, childPack_223_22, childPack_223_23, childPack_223_24, childPack_223_25, childPack_223_26, childPack_223_27, childPack_223_28, childPack_223_29, childPack_223_30, childPack_223_31, childPack_223_32, childPack_223_33, childPack_223_34, childPack_223_35, childPack_223_36, childPack_223_37, childPack_223_38, childPack_223_39, childPack_223_40, childPack_223_41, childPack_223_42, childPack_223_43, childPack_223_44]

def childReject_223 (ticket : GatePacket) : Bool :=
  let s := restore_223 ticket
  !runRefined frozenInputs frozenBanks lanes 10 10 cell target neg pairBits guard 9 s.1 s.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_frontier_223 : childGroups_223.flatten.map restore_223 = restart_223 := by decide +kernel


end PEqualNP.Lease125030FastLower.PlainOne
