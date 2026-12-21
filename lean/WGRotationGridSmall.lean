import WGRotationGrid48_72
import KernelRotationSum8
import KernelRotationSum10

/-! Complete the finite rotation comparisons in the kernel. -/

namespace TP144.Rot
set_option maxHeartbeats 6000000

set_option maxRecDepth 16384 in
theorem gridCheck96 : gridCheck 8 2 1000000 := by
  rw [gridCheck, uniformGridSum8_checked]
  decide +kernel

set_option maxRecDepth 16384 in
theorem gridCheck120 : gridCheck 10 2 1000000 := by
  rw [gridCheck, uniformGridSum10_checked]
  decide +kernel

theorem rotationGridChecks : RotationGridChecks :=
  ⟨gridCheck24, gridCheck48, gridCheck72, gridCheck96, gridCheck120⟩

end TP144.Rot

#print axioms TP144.Rot.gridCheck96
#print axioms TP144.Rot.gridCheck120
#print axioms TP144.Rot.rotationGridChecks
