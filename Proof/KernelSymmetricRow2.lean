module

public import Proof.WGThreeSymmetricNumerator

@[expose] public section

namespace TP144.Rot.Symmetric

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_2_0 : symmetricChunk 2 0 = 1362869983641600 := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_2_1 : symmetricChunk 2 1 = 1362869983641600 := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_2_2 : symmetricChunk 2 2 = -620098618864435200 := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_2_3 : symmetricChunk 2 3 = 18035954889523200 := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_2_4 : symmetricChunk 2 4 = -90050951931494400 := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_2_5 : symmetricChunk 2 5 = -90050951931494400 := by
  decide +kernel

theorem symmetricRow2_checked : (∑ j : Fin 6, symmetricChunk 2 j) = -779438827870617600 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change symmetricChunk 2 0 + (symmetricChunk 2 1 + (symmetricChunk 2 2 +
    (symmetricChunk 2 3 + (symmetricChunk 2 4 + symmetricChunk 2 5)))) = _
  rw [chunk_2_0, chunk_2_1, chunk_2_2, chunk_2_3, chunk_2_4, chunk_2_5]
  decide +kernel

end TP144.Rot.Symmetric
