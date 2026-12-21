module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! The rational integral in the bound for the angular remainder. -/
noncomputable section
namespace TP144.Qu
open MeasureTheory Set intervalIntegral

theorem central_remainder_rational_integral :
    (∫ v in (0:ℝ)..1, (1-v)^3/(1-(4/9:ℝ)*v)^7) = (1533:ℝ)/2500 := by
  let g (w : ℝ) := ((w-5/9)/(4/9))^3/w^7
  have hsub := mul_integral_comp_sub_mul (f:=g) (a:=0) (b:=1) (c:=(4/9:ℝ)) (d:=1)
  simp only [mul_zero, sub_zero, mul_one, show (1:ℝ)-4/9=5/9 by norm_num] at hsub
  have he (v : ℝ) : g (1-(4/9:ℝ)*v) = (1-v)^3/(1-(4/9:ℝ)*v)^7 := by
    unfold g
    rw [show ((1-(4/9:ℝ)*v)-5/9)/(4/9) = 1-v by ring]
  simp_rw [he] at hsub
  have h (w : ℝ) (hw : 0 < w) : g w = (9/4:ℝ)^3 *
      (w^(-4:ℤ) - (3*(5/9:ℝ))*w^(-5:ℤ)+(3*(5/9:ℝ)^2)*w^(-6:ℤ)-(5/9:ℝ)^3*w^(-7:ℤ)) := by
    unfold g
    simp only [zpow_neg, zpow_ofNat]
    field_simp [hw.ne']
    ring
  have hz : (0:ℝ) ∉ uIcc (5/9) 1 := by rw [uIcc_of_le (by norm_num)]; norm_num
  have hi (n : ℤ) : IntervalIntegrable (fun w : ℝ => w^n) volume (5/9) 1 :=
    intervalIntegrable_zpow (Or.inr hz)
  have hc : (∫ w in (5/9:ℝ)..1, g w) = ∫ w in (5/9:ℝ)..1, (9/4:ℝ)^3 *
      (w^(-4:ℤ) - (3*(5/9:ℝ))*w^(-5:ℤ)+(3*(5/9:ℝ)^2)*w^(-6:ℤ)-(5/9:ℝ)^3*w^(-7:ℤ)) := by
    apply integral_congr
    intro w hw
    rw [uIcc_of_le (by norm_num)] at hw
    exact h w ((by norm_num : (0:ℝ) < 5/9).trans_le hw.1)
  have h5 := (hi (-5)).const_mul (3*(5/9:ℝ))
  have h6 := (hi (-6)).const_mul (3*(5/9:ℝ)^2)
  have h7 := (hi (-7)).const_mul ((5/9:ℝ)^3)
  rw [hc, intervalIntegral.integral_const_mul, integral_sub (((hi (-4)).sub h5).add h6) h7,
    integral_add ((hi (-4)).sub h5) h6, integral_sub (hi (-4)) h5,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_zpow (n:=-4) (Or.inr ⟨by decide,hz⟩), integral_zpow (n:=-5) (Or.inr ⟨by decide,hz⟩),
    integral_zpow (n:=-6) (Or.inr ⟨by decide,hz⟩), integral_zpow (n:=-7) (Or.inr ⟨by decide,hz⟩)] at hsub
  norm_num at hsub ⊢
  linarith

end TP144.Qu

#print axioms TP144.Qu.central_remainder_rational_integral
