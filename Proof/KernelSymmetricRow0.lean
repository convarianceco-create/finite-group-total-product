module

public import Proof.WGThreeSymmetricNumerator

@[expose] public section

namespace TP144.Rot.Symmetric

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_0_0 : symmetricChunk 0 0 = 23194072645632000 := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_0_1 : symmetricChunk 0 1 = 23194072645632000 := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_0_2 : symmetricChunk 0 2 = -662225989533696000 := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_0_3 : symmetricChunk 0 3 = -111351213195264000 := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_0_4 : symmetricChunk 0 4 = -26124885216460800 := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_0_5 : symmetricChunk 0 5 = -26124885216460800 := by
  decide +kernel

theorem symmetricRow0_checked : (∑ j : Fin 6, symmetricChunk 0 j) = -779438827870617600 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change symmetricChunk 0 0 + (symmetricChunk 0 1 + (symmetricChunk 0 2 +
    (symmetricChunk 0 3 + (symmetricChunk 0 4 + symmetricChunk 0 5)))) = _
  rw [chunk_0_0, chunk_0_1, chunk_0_2, chunk_0_3, chunk_0_4, chunk_0_5]
  decide +kernel

end TP144.Rot.Symmetric
