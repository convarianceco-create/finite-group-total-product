module

public import Proof.WGSpinMoments
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! Radial and angular integrals for the squared spherical coordinates. -/
noncomputable section
namespace TP144.Qu
open intervalIntegral

def radialKernel (c k : ℕ) (t : ℝ) : ℝ := t^(2*c) * (1-t^2)^k

def radialMoment (c k : ℕ) : ℝ := ∫ t in (0 : ℝ)..1, radialKernel c k t

theorem radialKernel_continuous (c k : ℕ) : Continuous (radialKernel c k) := by
  unfold radialKernel
  fun_prop

private theorem radialMoment_split (c k : ℕ) :
    radialMoment c k = radialMoment c (k+1) + radialMoment (c+1) k := by
  rw [radialMoment, radialMoment, radialMoment,
    ← integral_add ((radialKernel_continuous c (k+1)).intervalIntegrable 0 1)
      ((radialKernel_continuous (c+1) k).intervalIntegrable 0 1)]
  apply integral_congr
  intro t _
  simp only [radialKernel, pow_succ, show 2*(c+1) = 2*c+2 by omega]
  ring

private theorem radialMoment_deriv (c k : ℕ) :
    (2*(c : ℝ)+1) * radialMoment c (k+1) = 2*((k : ℝ)+1) * radialMoment (c+1) k := by
  let f (t : ℝ) := t^(2*c+1) * (1-t^2)^(k+1)
  let df (t : ℝ) := (2*(c : ℝ)+1)*radialKernel c (k+1) t - 2*((k : ℝ)+1)*radialKernel (c+1) k t
  have hd (t : ℝ) : HasDerivAt f (df t) t := by
    have hg := ((hasDerivAt_id t).pow (2*c+1)).mul
      (((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).pow 2)).pow (k+1))
    convert hg using 1
    · funext x
      rfl
    · simp [df, radialKernel, Nat.cast_mul, show 2*(c+1) = (2*c+1)+1 by omega,
        pow_succ t (2*c+1)]
      ring
  have hdf : Continuous df := ((radialKernel_continuous c (k+1)).const_mul _).sub
    ((radialKernel_continuous (c+1) k).const_mul _)
  have hh := integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hdf.intervalIntegrable 0 1)
  have h₁ : f 1 = 0 := by simp [f]
  have h₀ : f 0 = 0 := by simp [f, pow_succ]
  rw [h₁, h₀, sub_zero] at hh
  change (∫ t in (0:ℝ)..1, (2*(c : ℝ)+1)*radialKernel c (k+1) t -
    2*((k : ℝ)+1)*radialKernel (c+1) k t) = 0 at hh
  rw [integral_sub ((radialKernel_continuous c (k+1)).const_mul _ |>.intervalIntegrable 0 1)
    ((radialKernel_continuous (c+1) k).const_mul _ |>.intervalIntegrable 0 1),
    integral_const_mul, integral_const_mul] at hh
  exact sub_eq_zero.mp hh

theorem radialMoment_eq (c k : ℕ) : radialMoment c k =
    (oddProduct c : ℝ) * 2^k * (k.factorial : ℝ) / (oddProduct (c+k+1) : ℝ) := by
  induction k with
  | zero =>
    simp only [radialMoment, radialKernel, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [integral_pow, oddProduct_succ]
    simp only [one_pow, zero_pow (by omega : 2*c+1 ≠ 0), sub_zero]
    push_cast
    have hp : (oddProduct c : ℝ) ≠ 0 := by exact_mod_cast (oddProduct_pos c).ne'
    simpa only [one_mul] using (mul_div_mul_right (1:ℝ) (2*(c:ℝ)+1) hp).symm
  | succ k ih =>
    have h : (2*(c : ℝ)+2*k+3) * radialMoment c (k+1) = 2*((k : ℝ)+1) * radialMoment c k := by
      linear_combination radialMoment_deriv c k - 2*((k : ℝ)+1) * radialMoment_split c k
    have hpos : 0 < 2*(c : ℝ)+2*k+3 := by positivity
    apply mul_left_cancel₀ hpos.ne'
    rw [h, ih, show c+(k+1)+1 = (c+k+1)+1 by omega, oddProduct_succ (c+k+1),
      Nat.factorial_succ, pow_succ]
    push_cast
    have hp : (oddProduct (c+k+1) : ℝ) ≠ 0 := by exact_mod_cast (oddProduct_pos _).ne'
    have he : 2*((c : ℝ)+k+1)+1 = 2*c+2*k+3 := by ring
    rw [he]
    field_simp [hpos.ne',hp]

end TP144.Qu

#print axioms TP144.Qu.radialMoment_eq
