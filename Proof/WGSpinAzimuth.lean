module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

/-! Symmetry and even moments of the azimuthal coordinate in the central disk. -/
noncomputable section
namespace TP144.Qu
open intervalIntegral

def azimuthAverage (f : ℝ → ℝ) : ℝ := (∫ θ in -Real.pi..Real.pi, f (Real.cos (3*θ))) / (2*Real.pi)

private theorem continuous_azimuth_integrand {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun θ : ℝ => f (Real.cos (3*θ))) := by fun_prop

theorem azimuthAverage_const (c : ℝ) : azimuthAverage (fun _ => c) = c := by
  rw [azimuthAverage, integral_const, smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring

theorem azimuthAverage_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    azimuthAverage (fun z => f z+g z) = azimuthAverage f+azimuthAverage g := by
  unfold azimuthAverage
  rw [integral_add ((continuous_azimuth_integrand hf).intervalIntegrable _ _)
    ((continuous_azimuth_integrand hg).intervalIntegrable _ _), add_div]

theorem azimuthAverage_const_mul (c : ℝ) (f : ℝ → ℝ) :
    azimuthAverage (fun z => c*f z) = c * azimuthAverage f := by
  unfold azimuthAverage
  rw [integral_const_mul, mul_div_assoc]

theorem azimuthAverage_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ z ∈ Set.Icc (-1) 1, f z ≤ g z) : azimuthAverage f ≤ azimuthAverage g := by
  unfold azimuthAverage
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply integral_mono (by linarith [Real.pi_pos])
    ((continuous_azimuth_integrand hf).intervalIntegrable _ _)
    ((continuous_azimuth_integrand hg).intervalIntegrable _ _)
  intro θ
  exact h _ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

theorem azimuthAverage_neg (f : ℝ → ℝ) : azimuthAverage (fun z => f (-z)) = azimuthAverage f := by
  have hp : Function.Periodic (fun θ : ℝ => f (Real.cos (3*θ))) (2*Real.pi) := by
    intro θ
    change f (Real.cos (3*(θ+2*Real.pi))) = _
    rw [show 3*(θ+2*Real.pi) = 3*θ+(3:ℕ)*(2*Real.pi) by norm_num; ring, Real.cos_add_nat_mul_two_pi]
  have ht (θ : ℝ) : -Real.cos (3*θ) = Real.cos (3*(θ+Real.pi/3)) := by
    rw [show 3*(θ+Real.pi/3) = 3*θ+Real.pi by ring, Real.cos_add_pi]
  unfold azimuthAverage
  simp_rw [ht]
  rw [integral_comp_add_right (fun θ => f (Real.cos (3*θ))) (Real.pi/3)]
  rw [show Real.pi+Real.pi/3 = (-Real.pi+Real.pi/3)+2*Real.pi by ring,
    hp.intervalIntegral_add_eq (-Real.pi+Real.pi/3) (-Real.pi), show -Real.pi+2*Real.pi = Real.pi by ring]

private theorem integral_azimuth_cos (n : ℕ) (hn : n ≠ 0) :
    (∫ θ in -Real.pi..Real.pi, Real.cos ((n:ℝ)*θ)) = 0 := by
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  rw [integral_comp_mul_left Real.cos h, integral_cos]
  simp [mul_neg, Real.sin_nat_mul_pi]

private theorem cos_sq_azimuth (t : ℝ) : Real.cos (3*t)^2 = (1+Real.cos (6*t))/2 := by
  rw [show 6*t = 2*(3*t) by ring, Real.cos_two_mul]
  ring

private theorem cos_four_azimuth (t : ℝ) : Real.cos (3*t)^4 =
    (3+4*Real.cos (6*t)+Real.cos (12*t))/8 := by
  have h := cos_sq_azimuth t
  have h' : Real.cos (6*t)^2 = (1+Real.cos (12*t))/2 := by
    rw [show 12*t = 2*(6*t) by ring, Real.cos_two_mul]
    ring
  rw [pow_mul _ 2 2, h, div_pow, add_sq, h']
  ring

theorem azimuthAverage_sq : azimuthAverage (fun z => z^2) = 1/2 := by
  unfold azimuthAverage
  simp_rw [cos_sq_azimuth]
  simp only [div_eq_mul_inv]
  rw [integral_mul_const, integral_add (continuous_const.intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t : ℝ => Real.cos (6*t)).intervalIntegrable _ _)]
  have h := integral_azimuth_cos 6 (by decide)
  norm_num only [Nat.cast_ofNat] at h
  rw [h, add_zero, integral_const, smul_eq_mul, mul_one]
  field_simp [Real.pi_ne_zero]
  ring

theorem azimuthAverage_four : azimuthAverage (fun z => z^4) = 3/8 := by
  unfold azimuthAverage
  simp_rw [cos_four_azimuth]
  have h₁ : Continuous (fun t : ℝ => 3+4*Real.cos (6*t)) := by fun_prop
  have h₂ : Continuous (fun t : ℝ => 4*Real.cos (6*t)) := by fun_prop
  simp only [div_eq_mul_inv]
  rw [integral_mul_const, integral_add (h₁.intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t : ℝ => Real.cos (12*t)).intervalIntegrable _ _),
    integral_add (continuous_const.intervalIntegrable _ _) (h₂.intervalIntegrable _ _), integral_const_mul]
  have h := integral_azimuth_cos 6 (by decide)
  have h' := integral_azimuth_cos 12 (by decide)
  norm_num only [Nat.cast_ofNat] at h h'
  rw [h,h',mul_zero,add_zero,add_zero,integral_const,smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring

end TP144.Qu

#print axioms TP144.Qu.azimuthAverage_neg
#print axioms TP144.Qu.azimuthAverage_sq
#print axioms TP144.Qu.azimuthAverage_four
