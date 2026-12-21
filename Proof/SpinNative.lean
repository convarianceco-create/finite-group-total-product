module

public import Proof.WGSpinKernelSix
public import Proof.WGSpinTetraIntegral

@[expose] public section

/-! Compute the signed spin value through the exact tetrahedral moment.
The module name is retained for the existing import interface. -/
open Four FiniteChecks TP144.Qu

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem spin_computation :
    answer 12 * (d144 : ℤ) * 3^54 =
      (2:ℤ)^144 * (2 * a144) * (2 * Nat.factorial 144) := by
  have hn : 0 ≤ tetraMoment 6 := by exact_mod_cast tetraMoment_nonneg 6 (by decide)
  have hd : (d144 : ℚ) ≠ 0 := by exact_mod_cast row144.1.ne'
  have hr := tetraHalfLoad_144_checked
  change (3:ℚ)^54 * |tetraMoment 6| / (2*16^12) = (a144 : ℚ) / d144 at hr
  rw [abs_of_nonneg hn, div_eq_div_iff (by norm_num) hd] at hr
  have ha := answer_eq_rat 6 (by decide)
  change (answer 12 : ℚ) =
    (((16:ℚ)^24 * (2*(Nat.factorial 144 : ℚ))) * (-1)^6) * tetraMoment 6 at ha
  rw [show (-1:ℚ)^6 = 1 by norm_num, mul_one] at ha
  have hp : (2:ℚ)^144 = 16^24 * 16^12 := by norm_num
  have h : (answer 12 : ℚ) * (d144 : ℚ) * 3^54 =
      (2:ℚ)^144 * (2*(a144 : ℚ)) * (2*(Nat.factorial 144 : ℚ)) := by
    rw [ha]
    calc
      _ = ((16:ℚ)^24 * (2*(Nat.factorial 144 : ℚ))) *
          ((3:ℚ)^54 * tetraMoment 6 * d144) := by ring
      _ = _ := by rw [hr, hp]; ring
  exact_mod_cast h

#print axioms spin_computation
