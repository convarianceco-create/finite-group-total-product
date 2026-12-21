module

public import Proof.WGDihedralIntegral
public import Mathlib.Data.Nat.Choose.Central

@[expose] public section

/-! The sharp small-order comparison and the decreasing tail for the six-letter alphabet. -/
noncomputable section
open Finset Set MeasureTheory
open scoped Interval
namespace TotalProduct.Dihedral

def radialScale : ℝ := (3 : ℝ) ^ (3/2 : ℝ)

theorem radialScale_pos : 0 < radialScale := by unfold radialScale; positivity

theorem radialScale_sq : radialScale^2 = 27 := by
  unfold radialScale
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 3),
    show (3/2 : ℝ)*(2:ℕ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  norm_num

theorem scale_at_four_mul (p : ℕ) : scale (4*p) = radialScale^p := by
  unfold scale radialScale
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 3)]
  congr 1
  push_cast
  ring

private theorem cube_value (u : ℝ) : diagonalValue 3 u = 1 - 3*radialVariable u := by
  unfold diagonalValue radialVariable
  ring

private theorem step_poly {v : ℝ} (hv : 0 ≤ v) (hV : v ≤ 1/4) :
    v^3*(1-3*v)^2 ≤ 4/3125 := by
  have hc : 0 ≤ 12/5-9*v := by linarith
  have hp : 0 ≤ v^2 * (12/5-9*v) + (8/25)*v + 4/125 := by positivity
  have h := mul_nonneg (sq_nonneg (v-1/5)) hp
  nlinarith only [h]

private theorem three_radial_step (r : ℕ) (hr : 0 < r) :
    radialMass 3 (r+1) ≤ (4/3125)*radialMass 3 r := by
  rw [radialMass, radialMass, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ ?_
  · exact (show Continuous (fun u : ℝ =>
      radialVariable u^(3*(r+1)-1)*diagonalValue 3 u^(2*(r+1))) by
      unfold radialVariable diagonalValue; fun_prop).intervalIntegrable _ _
  · exact (show Continuous (fun u : ℝ => (4/3125:ℝ) *
      (radialVariable u^(3*r-1)*diagonalValue 3 u^(2*r))) by
      unfold radialVariable diagonalValue; fun_prop).intervalIntegrable _ _
  · intro u hu
    let v := radialVariable u
    obtain ⟨hv,hV⟩ := radialVariable_bounds hu
    rw [cube_value, show 3*(r+1)-1 = (3*r-1)+3 by omega,
      show 2*(r+1) = 2*r+2 by omega, pow_add v (3*r-1) 3, pow_add]
    have hbase : 0 ≤ v^(3*r-1)*(1-3*v)^(2*r) := by
      rw [pow_mul (1-3*v) 2 r]
      exact mul_nonneg (pow_nonneg hv _) (pow_nonneg (sq_nonneg _) _)
    calc
      _ = (v^(3*r-1)*(1-3*v)^(2*r)) * (v^3*(1-3*v)^2) := by ring
      _ ≤ (v^(3*r-1)*(1-3*v)^(2*r)) * (4/3125) :=
        mul_le_mul_of_nonneg_left (step_poly hv hV) hbase
      _ = _ := by ring

private theorem three_prefactor_step (r : ℕ) (hr : 2 ≤ r) :
    ((2*(r+1)).choose (r+1) : ℝ) * (3*(r+1))/2 ≤
      5 * (((2*r).choose r : ℝ) * (3*r)/2) := by
  have h : ((r:ℝ) + 1) * ((2*(r+1)).choose (r+1) : ℝ) =
      2 * (2*(r:ℝ)+1) * ((2*r).choose r : ℝ) := by
    exact_mod_cast (by simpa only [Nat.centralBinom_eq_two_mul_choose] using Nat.succ_mul_centralBinom_succ r)
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hle : 2*(2*(r:ℝ)+1) ≤ 5*r := by linarith
  have hb : 0 ≤ ((2*r).choose r : ℝ) := by positivity
  nlinarith only [h,mul_le_mul_of_nonneg_right hle hb]

private theorem step_scale : radialScale^3 * (20/3125) ≤ 1 := by
  apply (pow_le_pow_iff_left₀ (by unfold radialScale; positivity) zero_le_one two_ne_zero).mp
  rw [mul_pow, pow_right_comm radialScale 3 2, radialScale_sq]
  norm_num

private theorem three_load_step (r : ℕ) (hr : 2 ≤ r) :
    radialLoad 3 (r+1) ≤ radialLoad 3 r := by
  let A := ((2*r).choose r : ℝ) * (3*r)/2
  let A' := ((2*(r+1)).choose (r+1) : ℝ) * (3*(r+1))/2
  have hA : A' ≤ 5*A := three_prefactor_step r hr
  have hR := three_radial_step r (by omega)
  have hS : scale (4*(3*(r+1))) = radialScale^3 * scale (4*(3*r)) := by
    rw [scale_at_four_mul, scale_at_four_mul, Nat.mul_succ, pow_add, mul_comm]
  have hl : 0 ≤ radialLoad 3 r :=
    mul_nonneg (mul_nonneg (scale_pos _).le (by positivity)) (radialMass_nonneg _ _)
  calc
    radialLoad 3 (r+1) = (radialScale^3 * scale (4*(3*r))) * A' * radialMass 3 (r+1) := by
      unfold radialLoad A'
      rw [hS]
      push_cast
      ring
    _ ≤ (radialScale^3 * scale (4*(3*r))) * (5*A) * ((4/3125)*radialMass 3 r) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hA (mul_nonneg (pow_nonneg radialScale_pos.le _) (scale_pos _).le))
        hR (radialMass_nonneg _ _) ?_
      exact mul_nonneg (mul_nonneg (pow_nonneg radialScale_pos.le _) (scale_pos _).le) (by unfold A; positivity)
    _ = radialLoad 3 r * (radialScale^3 * (20/3125)) := by
      unfold radialLoad A
      push_cast
      ring
    _ ≤ radialLoad 3 r := mul_le_of_le_one_right hl step_scale

private theorem three_base_one :
    (((2*1).choose 1 : ℝ) * (((3 : ℕ) : ℝ)*((1 : ℕ) : ℝ))/2) * radialMass 3 1 = 1/70 := by
  rw [radialMass_eq 3 1 (by decide)]
  norm_num [radialNumerator, blockCoefficient, rootSign, sum_range_succ, Nat.choose, Nat.factorial]

private theorem three_base_two :
    (((2*2).choose 2 : ℝ) * (((3 : ℕ) : ℝ)*((2 : ℕ) : ℝ))/2) * radialMass 3 2 = 277/3233230 := by
  rw [radialMass_eq 3 2 (by decide)]
  norm_num [radialNumerator, blockCoefficient, rootSign, sum_range_succ, Nat.choose, Nat.factorial]

theorem dihedral_three_small : radialLoad 3 1 ≤ 2005/1000 := by
  rw [radialLoad, mul_assoc, three_base_one, scale_at_four_mul]
  change radialScale^3 * (1/70) ≤ _
  apply (pow_le_pow_iff_left₀ (by unfold radialScale; positivity) (by norm_num) two_ne_zero).mp
  rw [mul_pow, pow_right_comm radialScale 3 2, radialScale_sq]
  norm_num

theorem dihedral_three_large (r : ℕ) (hr : 2 ≤ r) : radialLoad 3 r ≤ 1710/1000 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction s with
  | zero =>
    rw [Nat.add_zero, radialLoad, mul_assoc, three_base_two, scale_at_four_mul,
      show 3*2 = 2*3 by decide, pow_mul, radialScale_sq]
    norm_num
  | succ s ih => exact (three_load_step (2+s) (by omega)).trans ih

end TotalProduct.Dihedral

#print axioms TotalProduct.Dihedral.dihedral_three_small
#print axioms TotalProduct.Dihedral.dihedral_three_large

