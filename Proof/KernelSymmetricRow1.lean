module

public import Proof.WGThreeSymmetricNumerator

@[expose] public section

namespace TP144.Rot.Symmetric

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_1_0 : symmetricChunk 1 0 = 23194072645632000 := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_1_1 : symmetricChunk 1 1 = 23194072645632000 := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_1_2 : symmetricChunk 1 2 = -662225989533696000 := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_1_3 : symmetricChunk 1 3 = -111351213195264000 := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_1_4 : symmetricChunk 1 4 = -26124885216460800 := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_1_5 : symmetricChunk 1 5 = -26124885216460800 := by
  decide +kernel

theorem symmetricRow1_checked : (∑ j : Fin 6, symmetricChunk 1 j) = -779438827870617600 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change symmetricChunk 1 0 + (symmetricChunk 1 1 + (symmetricChunk 1 2 +
    (symmetricChunk 1 3 + (symmetricChunk 1 4 + symmetricChunk 1 5)))) = _
  rw [chunk_1_0, chunk_1_1, chunk_1_2, chunk_1_3, chunk_1_4, chunk_1_5]
  decide +kernel

end TP144.Rot.Symmetric
