module

public import Proof.WGSpinMomentTable

@[expose] public section

/-! Small norm comparisons for the quaternion degree-two branch. -/
namespace TP144.Qu

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem spinRowCheck24 : spinRowCheck 1 := by
  apply spinRowCheck_of_tetraHalfLoad 1 (by decide) (by decide)
  exact le_of_eq (by decide +kernel)

theorem spinRowCheck48 : spinRowCheck 2 := by
  apply spinRowCheck_of_tetraHalfLoad 2 (by decide) (by decide)
  exact le_of_eq (by decide +kernel)

end TP144.Qu

#print axioms TP144.Qu.spinRowCheck24
#print axioms TP144.Qu.spinRowCheck48
