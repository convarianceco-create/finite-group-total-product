module

public import Proof.WGThreeSymmetricNumerator

@[expose] public section

namespace TP144.Rot.Symmetric

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_4_0 : symmetricChunk 4 0 = 3118227259392000 := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_4_1 : symmetricChunk 4 1 = 3118227259392000 := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_4_2 : symmetricChunk 4 2 = 797037749364326400 := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_4_3 : symmetricChunk 4 3 = -106817944839782400 := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_4_4 : symmetricChunk 4 4 = 42598917262540800 := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_4_5 : symmetricChunk 4 5 = 42598917262540800 := by
  decide +kernel

theorem symmetricRow4_checked : (∑ j : Fin 6, symmetricChunk 4 j) = 781654093568409600 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change symmetricChunk 4 0 + (symmetricChunk 4 1 + (symmetricChunk 4 2 +
    (symmetricChunk 4 3 + (symmetricChunk 4 4 + symmetricChunk 4 5)))) = _
  rw [chunk_4_0, chunk_4_1, chunk_4_2, chunk_4_3, chunk_4_4, chunk_4_5]
  decide +kernel

end TP144.Rot.Symmetric
