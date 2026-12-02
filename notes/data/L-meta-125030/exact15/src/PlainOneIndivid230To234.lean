import PlainOnePackedData

namespace PEqualNP.Lease125030FastLower.PlainOne

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma numerical_230 : batchCompute 10 (packetGroup_46.getD 0 (false,0,0,0)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma numerical_231 : batchCompute 10 (packetGroup_46.getD 1 (false,0,0,0)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma numerical_232 : batchCompute 10 (packetGroup_46.getD 2 (false,0,0,0)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
lemma numerical_233 : batchCompute 10 (packetGroup_46.getD 3 (false,0,0,0)) = true := by decide +kernel

end PEqualNP.Lease125030FastLower.PlainOne
