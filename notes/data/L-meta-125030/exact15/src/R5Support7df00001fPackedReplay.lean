import R5Support7df00001fPackedData

namespace PEqualNP.Lease125030FastLower.R5Support7df00001f

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma packedCheck_0 : packetGroup_0.all (batchCompute 8) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma packedCheck_1 : packetGroup_1.all (batchCompute 8) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma packedCheck_2 : packetGroup_2.all (batchCompute 8) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma packedCheck_3 : packetGroup_3.all (batchCompute 8) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma packedCheck_4 : packetGroup_4.all (batchCompute 8) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma packedCheck_5 : packetGroup_5.all (batchCompute 8) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma packedCheck_6 : packetGroup_6.all (batchCompute 8) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma packedCheck_7 : packetGroup_7.all (batchCompute 8) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma packedCheck_8 : packetGroup_8.all (batchCompute 8) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma packedCheck_9 : packetGroup_9.all (batchCompute 8) = true := by decide +kernel

theorem checkedRoots : roots.all refinedResult = true := by
  apply assemble
  simp only [packetGroups, List.all_cons, List.all_nil, packedCheck_0, packedCheck_1, packedCheck_2, packedCheck_3, packedCheck_4, packedCheck_5, packedCheck_6, packedCheck_7, packedCheck_8, packedCheck_9, Bool.and_self]

end PEqualNP.Lease125030FastLower.R5Support7df00001f
