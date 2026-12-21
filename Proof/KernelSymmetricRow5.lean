module

public import Proof.WGThreeSymmetricNumerator

@[expose] public section

namespace TP144.Rot.Symmetric

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_5_0 : symmetricChunk 5 0 = 3118227259392000 := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_5_1 : symmetricChunk 5 1 = 3118227259392000 := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_5_2 : symmetricChunk 5 2 = 797037749364326400 := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_5_3 : symmetricChunk 5 3 = -106817944839782400 := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_5_4 : symmetricChunk 5 4 = 42598917262540800 := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem chunk_5_5 : symmetricChunk 5 5 = 42598917262540800 := by
  decide +kernel

theorem symmetricRow5_checked : (∑ j : Fin 6, symmetricChunk 5 j) = 781654093568409600 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change symmetricChunk 5 0 + (symmetricChunk 5 1 + (symmetricChunk 5 2 +
    (symmetricChunk 5 3 + (symmetricChunk 5 4 + symmetricChunk 5 5)))) = _
  rw [chunk_5_0, chunk_5_1, chunk_5_2, chunk_5_3, chunk_5_4, chunk_5_5]
  decide +kernel

end TP144.Rot.Symmetric
