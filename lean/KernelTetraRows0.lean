import KernelTetraMonomialLookup

namespace TP144.Qu
open TotalProduct Kernel TotalProduct.KernelArithmetic

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

private theorem chunk_1_0 : tetraChunk monomialLookup 1 0 2 =
    14939769600 := by decide +kernel

private theorem numerator1 : tetraNumerator monomialLookup 1 = 14939769600 := by
  rw [tetraNumerator_eq_chunk]
  change tetraChunk monomialLookup 1 0 2 = _
  rw [chunk_1_0]

theorem tetraRow1_checked : 0 < (row (24*1)).2 ∧
    tetraHalfLoad 1 (tetraMoment 1) = ((row (24*1)).1 : ℚ) / ((row (24*1)).2 : ℚ) := by
  rw [halfLoad_of_exact_numerator monomialLookup monomialLookup_eq (by decide) numerator1,
    ← cachedOddProduct_eq]
  decide +kernel

private theorem chunk_2_0 : tetraChunk monomialLookup 2 0 4 =
    16870252486943840624640000 := by decide +kernel

private theorem numerator2 : tetraNumerator monomialLookup 2 = 16870252486943840624640000 := by
  rw [tetraNumerator_eq_chunk]
  change tetraChunk monomialLookup 2 0 4 = _
  rw [chunk_2_0]

theorem tetraRow2_checked : 0 < (row (24*2)).2 ∧
    tetraHalfLoad 2 (tetraMoment 2) = ((row (24*2)).1 : ℚ) / ((row (24*2)).2 : ℚ) := by
  rw [halfLoad_of_exact_numerator monomialLookup monomialLookup_eq (by decide) numerator2,
    ← cachedOddProduct_eq]
  decide +kernel

private theorem chunk_3_0 : tetraChunk monomialLookup 3 0 6 =
    4312412772979029458518398830755184640000000 := by decide +kernel

private theorem numerator3 : tetraNumerator monomialLookup 3 = 4312412772979029458518398830755184640000000 := by
  rw [tetraNumerator_eq_chunk]
  change tetraChunk monomialLookup 3 0 6 = _
  rw [chunk_3_0]

theorem tetraRow3_checked : 0 < (row (24*3)).2 ∧
    tetraHalfLoad 3 (tetraMoment 3) = ((row (24*3)).1 : ℚ) / ((row (24*3)).2 : ℚ) := by
  rw [halfLoad_of_exact_numerator monomialLookup monomialLookup_eq (by decide) numerator3,
    ← cachedOddProduct_eq]
  decide +kernel

private theorem chunk_4_0 : tetraChunk monomialLookup 4 0 8 =
    40747744790362211814919188990243622730546583907074048000000000 := by decide +kernel

private theorem numerator4 : tetraNumerator monomialLookup 4 = 40747744790362211814919188990243622730546583907074048000000000 := by
  rw [tetraNumerator_eq_chunk]
  change tetraChunk monomialLookup 4 0 8 = _
  rw [chunk_4_0]

theorem tetraRow4_checked : 0 < (row (24*4)).2 ∧
    tetraHalfLoad 4 (tetraMoment 4) = ((row (24*4)).1 : ℚ) / ((row (24*4)).2 : ℚ) := by
  rw [halfLoad_of_exact_numerator monomialLookup monomialLookup_eq (by decide) numerator4,
    ← cachedOddProduct_eq]
  decide +kernel

end TP144.Qu
