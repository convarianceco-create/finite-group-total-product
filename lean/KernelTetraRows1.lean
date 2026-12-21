import KernelTetraMonomialLookup

namespace TP144.Qu
open TotalProduct Kernel TotalProduct.KernelArithmetic

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

private theorem chunk_5_0 : tetraChunk monomialLookup 5 0 8 =
    5797589304048058756798736340051767216914242646578673121191922587729920000000000000 := by decide +kernel
private theorem chunk_5_1 : tetraChunk monomialLookup 5 8 2 =
    239097097023745602148236250703857851571926458588900804420725309440000000000000 := by decide +kernel

private theorem numerator5 : tetraNumerator monomialLookup 5 = 5797828401145082502400884576302471074765814573037262021996343313039360000000000000 := by
  rw [tetraNumerator_eq_chunk]
  change tetraChunk monomialLookup 5 0 10 = _
  rw [show tetraChunk monomialLookup 5 0 10 =
    tetraChunk monomialLookup 5 0 8 + tetraChunk monomialLookup 5 8 2 from
      tetraChunk_append monomialLookup 5 0 8 2]
  rw [chunk_5_0, chunk_5_1]
  decide +kernel

theorem tetraRow5_checked : 0 < (row (24*5)).2 ∧
    tetraHalfLoad 5 (tetraMoment 5) = ((row (24*5)).1 : ℚ) / ((row (24*5)).2 : ℚ) := by
  rw [halfLoad_of_exact_numerator monomialLookup monomialLookup_eq (by decide) numerator5,
    ← cachedOddProduct_eq]
  decide +kernel

private theorem chunk_6_0 : tetraChunk monomialLookup 6 0 8 =
    7244314285687798184975515141827752199855588710624290303226949327664126591033645590896640000000000000000 := by decide +kernel
private theorem chunk_6_1 : tetraChunk monomialLookup 6 8 4 =
    3842573101943401372591532257671445081636452590332580540938131998998377706613658624000000000000000000 := by decide +kernel

private theorem numerator6 : tetraNumerator monomialLookup 6 = 7248156858789741586348106674085423644937225163214622883767887459663124968740259249520640000000000000000 := by
  rw [tetraNumerator_eq_chunk]
  change tetraChunk monomialLookup 6 0 12 = _
  rw [show tetraChunk monomialLookup 6 0 12 =
    tetraChunk monomialLookup 6 0 8 + tetraChunk monomialLookup 6 8 4 from
      tetraChunk_append monomialLookup 6 0 8 4]
  rw [chunk_6_0, chunk_6_1]
  decide +kernel

theorem tetraRow6_checked : 0 < (row (24*6)).2 ∧
    tetraHalfLoad 6 (tetraMoment 6) = ((row (24*6)).1 : ℚ) / ((row (24*6)).2 : ℚ) := by
  rw [halfLoad_of_exact_numerator monomialLookup monomialLookup_eq (by decide) numerator6,
    ← cachedOddProduct_eq]
  decide +kernel

private theorem chunk_7_0 : tetraChunk monomialLookup 7 0 8 =
    55405453482979205234892259778024694761566873275107171823355938108317793451467581765999860148995481430107750400000000000000000 := by decide +kernel
private theorem chunk_7_1 : tetraChunk monomialLookup 7 8 6 =
    157646060726383621424838104243421533339292672553935518469540622165068977344741803284199289601207038820352000000000000000000 := by decide +kernel

private theorem numerator7 : tetraNumerator monomialLookup 7 = 55563099543705588856317097882268116294906165947661107341825478730482862428812323569284059438596688468928102400000000000000000 := by
  rw [tetraNumerator_eq_chunk]
  change tetraChunk monomialLookup 7 0 14 = _
  rw [show tetraChunk monomialLookup 7 0 14 =
    tetraChunk monomialLookup 7 0 8 + tetraChunk monomialLookup 7 8 6 from
      tetraChunk_append monomialLookup 7 0 8 6]
  rw [chunk_7_0, chunk_7_1]
  decide +kernel

theorem tetraRow7_checked : 0 < (row (24*7)).2 ∧
    tetraHalfLoad 7 (tetraMoment 7) = ((row (24*7)).1 : ℚ) / ((row (24*7)).2 : ℚ) := by
  rw [halfLoad_of_exact_numerator monomialLookup monomialLookup_eq (by decide) numerator7,
    ← cachedOddProduct_eq]
  decide +kernel

private theorem chunk_8_0 : tetraChunk monomialLookup 8 0 8 =
    1999894407866997388371019944326350607152277361747737916373364059642947008200651509672167612428281353555282925754642047981551616000000000000000000000 := by decide +kernel
private theorem chunk_8_1 : tetraChunk monomialLookup 8 8 8 =
    19369904605570327775143495305551624806790816483105001728656747349443302390713281030145848587332659011618911350274712356290560000000000000000000000 := by decide +kernel

private theorem numerator8 : tetraNumerator monomialLookup 8 = 2019264312472567716146163439631902231959068178230842918102020806992390310591364790702313461015614012566901837104916760337842176000000000000000000000 := by
  rw [tetraNumerator_eq_chunk]
  change tetraChunk monomialLookup 8 0 16 = _
  rw [show tetraChunk monomialLookup 8 0 16 =
    tetraChunk monomialLookup 8 0 8 + tetraChunk monomialLookup 8 8 8 from
      tetraChunk_append monomialLookup 8 0 8 8]
  rw [chunk_8_0, chunk_8_1]
  decide +kernel

theorem tetraRow8_checked : 0 < (row (24*8)).2 ∧
    tetraHalfLoad 8 (tetraMoment 8) = ((row (24*8)).1 : ℚ) / ((row (24*8)).2 : ℚ) := by
  rw [halfLoad_of_exact_numerator monomialLookup monomialLookup_eq (by decide) numerator8,
    ← cachedOddProduct_eq]
  decide +kernel

end TP144.Qu
