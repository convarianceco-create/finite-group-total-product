module

public import Proof.WGSpinSmallChecks

@[expose] public section

/-! Finite spin comparisons at the remaining orders that use rotation grids. -/
namespace TP144.Qu

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem spinRowCheck72 : spinRowCheck 3 := by
  apply spinRowCheck_of_tetraHalfLoad 3 (by decide) (by decide)
  exact le_of_eq (by decide +kernel)

theorem spinRowCheck96 : spinRowCheck 4 := by
  apply spinRowCheck_of_tetraHalfLoad 4 (by decide) (by decide)
  exact le_of_eq (by decide +kernel)

theorem spinRowCheck120 : spinRowCheck 5 := by
  apply spinRowCheck_of_tetraHalfLoad 5 (by decide) (by decide)
  exact le_of_eq (by decide +kernel)

end TP144.Qu

#print axioms TP144.Qu.spinRowCheck72
#print axioms TP144.Qu.spinRowCheck96
#print axioms TP144.Qu.spinRowCheck120
