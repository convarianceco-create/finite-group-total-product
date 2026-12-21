module

public import Proof.KernelRotationSum12

@[expose] public section

/-! Exact evaluation of the three-dimensional order-144 comparison. -/

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem rot_computation : TP144.RotIntegerCheck := by
  rw [TP144.RotIntegerCheck, TP144.Rot.answer3_eq_gridSum, TP144.Rot.uniformGridSum12_checked]
  decide +kernel

theorem rotation_evaluated : TP144.Eval3 := TP144.rot_of_check rot_computation

#print axioms rot_computation
#print axioms rotation_evaluated
