module

public import Proof.WGRotationChecks

@[expose] public section

/-! Kernel verification of the order-24 integer comparison. -/

namespace TP144.Rot

set_option maxRecDepth 16384 in
theorem gridCheck24 : gridCheck 2 64 1000 := by
  have h : (uniformGridSum 2).natAbs = 6042026427442790400 := by decide +kernel
  unfold gridCheck
  rw [h]
  decide

end TP144.Rot

#print axioms TP144.Rot.gridCheck24
