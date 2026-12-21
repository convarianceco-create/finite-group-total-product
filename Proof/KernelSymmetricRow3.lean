module

public import Proof.WGThreeSymmetricNumerator

@[expose] public section

namespace TP144.Rot.Symmetric

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_3_0 : symmetricChunk 3 0 = -41000474640384000 := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_3_1 : symmetricChunk 3 1 = -41000474640384000 := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_3_2 : symmetricChunk 3 2 = -9911708732620800 := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_3_3 : symmetricChunk 3 3 = 804109342998528000 := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_3_4 : symmetricChunk 3 4 = 34728704291635200 := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_3_5 : symmetricChunk 3 5 = 34728704291635200 := by
  decide +kernel

theorem symmetricRow3_checked : (∑ j : Fin 6, symmetricChunk 3 j) = 781654093568409600 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change symmetricChunk 3 0 + (symmetricChunk 3 1 + (symmetricChunk 3 2 +
    (symmetricChunk 3 3 + (symmetricChunk 3 4 + symmetricChunk 3 5)))) = _
  rw [chunk_3_0, chunk_3_1, chunk_3_2, chunk_3_3, chunk_3_4, chunk_3_5]
  decide +kernel

end TP144.Rot.Symmetric
