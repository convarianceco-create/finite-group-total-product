module

public import Proof.WGSpinMomentTable

@[expose] public section

/-! The exact rational half load at order 144. -/
namespace TP144.Qu
open FiniteChecks

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem tetraHalfLoad_144_checked :
    tetraHalfLoad 6 (tetraMoment 6) = (a144 : ℚ) / d144 := by
  decide +kernel

end TP144.Qu

#print axioms TP144.Qu.tetraHalfLoad_144_checked
