import R5Supportdf7dc0037PackedData

namespace PEqualNP.Lease125030FastLower.R5Supportdf7dc0037

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma packedCheck_62_0 :
    batchCompute 9 (packetGroup_62.getD 0 (false,0,0,0)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma packedCheck_62_1 :
    batchCompute 9 (packetGroup_62.getD 1 (false,0,0,0)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma packedCheck_62_2 :
    batchCompute 9 (packetGroup_62.getD 2 (false,0,0,0)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma packedCheck_62_3 :
    batchCompute 9 (packetGroup_62.getD 3 (false,0,0,0)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma packedCheck_62 : packetGroup_62.all (batchCompute 9) = true := by
  apply List.all_eq_true.mpr
  intro x hm
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hm
  have fit : j < 4 := by simpa only [packetGroup_62, List.length_cons, List.length_nil] using hj
  have showSlot (i : Nat) (hi : i < 4) : batchCompute 9 (packetGroup_62.getD i (false,0,0,0)) = true := by
    interval_cases i
    · exact packedCheck_62_0
    · exact packedCheck_62_1
    · exact packedCheck_62_2
    · exact packedCheck_62_3
  have tested := showSlot j fit
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at tested
  exact eq ▸ tested

end PEqualNP.Lease125030FastLower.R5Supportdf7dc0037
