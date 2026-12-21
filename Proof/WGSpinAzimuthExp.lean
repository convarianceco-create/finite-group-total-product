module

public import Proof.WGSpinAzimuth
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-! The central angular estimates, including the fourth-order integral remainder. -/
noncomputable section
namespace TP144.Qu
open intervalIntegral

def azimuthExp (x : ℝ) : ℝ := azimuthAverage (fun z => Real.exp (x*z))

def azimuthExpWeighted (x : ℝ) : ℝ := azimuthAverage (fun z => z*Real.exp (x*z))

def azimuthRemainder (x : ℝ) : ℝ := ∫ v in (0:ℝ)..1, (1-v)^3*(1+Real.exp (v*x))

private theorem azimuthExp_eq_cosh (x : ℝ) : azimuthExp x = azimuthAverage (fun z => Real.cosh (x*z)) := by
  let f (z : ℝ) := Real.exp (x*z)
  have h : Continuous f := by unfold f; fun_prop
  have hn : Continuous (fun z : ℝ => f (-z)) := h.comp continuous_neg
  have he : (fun z => Real.cosh (x*z)) = fun z => (1/2:ℝ)*(f z+f (-z)) := by
    funext z
    rw [Real.cosh_eq]
    simp only [f, mul_neg]
    ring
  rw [azimuthExp, he, azimuthAverage_const_mul, azimuthAverage_add h hn, azimuthAverage_neg]
  change azimuthAverage f = _
  ring

private theorem azimuthExpWeighted_eq_sinh (x : ℝ) :
    azimuthExpWeighted x = azimuthAverage (fun z => z*Real.sinh (x*z)) := by
  let f (z : ℝ) := z*Real.exp (x*z)
  have h : Continuous f := by unfold f; fun_prop
  have hn : Continuous (fun z : ℝ => f (-z)) := h.comp continuous_neg
  have he : (fun z => z*Real.sinh (x*z)) = fun z => (1/2:ℝ)*(f z+f (-z)) := by
    funext z
    rw [Real.sinh_eq]
    simp only [f, mul_neg]
    ring
  rw [azimuthExpWeighted, he, azimuthAverage_const_mul, azimuthAverage_add h hn, azimuthAverage_neg]
  change azimuthAverage f = _
  ring

private theorem cosh_fourth_remainder (x : ℝ) : Real.cosh x =
    1+x^2/2+x^4/6*(∫ v in (0:ℝ)..1, (1-v)^3*Real.cosh (x*v)) := by
  by_cases he : x = 0
  · simp [he]
  let F (u : ℝ) := (x-u)^3*Real.sinh u+3*((x-u)^2*Real.cosh u)+6*((x-u)*Real.sinh u)+6*Real.cosh u
  have hd (u : ℝ) : HasDerivAt F ((x-u)^3*Real.cosh u) u := by
    have hw := (hasDerivAt_const u x).sub (hasDerivAt_id u)
    have hs := Real.hasDerivAt_sinh u
    have hc := Real.hasDerivAt_cosh u
    have h := (((((hw.pow 3).mul hs).add (((hw.pow 2).mul hc).const_mul 3)).add
      ((hw.mul hs).const_mul 6))).add (hc.const_mul 6)
    convert h using 1
    · funext y
      rfl
    · simp
      ring
  have hcont : Continuous (fun u : ℝ => (x-u)^3*Real.cosh u) := by fun_prop
  have h := integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hcont.intervalIntegrable 0 x)
  have hchange := integral_comp_mul_left (fun u : ℝ => (x-u)^3*Real.cosh u) (a:=0) (b:=1) he
  simp only [mul_zero, mul_one, smul_eq_mul] at hchange
  simp_rw [show ∀ v : ℝ, (x-x*v)^3*Real.cosh (x*v) = x^3*((1-v)^3*Real.cosh (x*v)) by
    intro v; rw [show x-x*v = x*(1-v) by ring, mul_pow, mul_assoc]] at hchange
  rw [integral_const_mul] at hchange
  have hsub : (∫ u in (0:ℝ)..x, (x-u)^3*Real.cosh u) =
      x^4 * (∫ v in (0:ℝ)..1, (1-v)^3*Real.cosh (x*v)) := by
    field_simp [he] at hchange
    linear_combination -hchange
  rw [hsub, show F x = 6*Real.cosh x by simp [F], show F 0 = 3*x^2+6 by simp [F]] at h
  linear_combination -h/6

private theorem cosh_azimuth_bound {x z : ℝ} (hx : 0 ≤ x) (hz : |z| ≤ 1) :
    Real.cosh (x*z) ≤ 1+x^2/2*z^2+(x^4/12*azimuthRemainder x)*z^4 := by
  let w := x*|z|
  have hw : 0 ≤ w := mul_nonneg hx (abs_nonneg _)
  have hwx : w ≤ x := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hz hx
  have hwcosh : Real.cosh (x*z) = Real.cosh w := by rw [← Real.cosh_abs (x*z), abs_mul, abs_of_nonneg hx]
  have hc₁ : Continuous (fun v : ℝ => (1-v)^3*Real.cosh (w*v)) := by fun_prop
  have hc₂ : Continuous (fun v : ℝ => (1-v)^3*((1+Real.exp (v*x))/2)) := by fun_prop
  have hbound : (∫ v in (0:ℝ)..1, (1-v)^3*Real.cosh (w*v)) ≤ azimuthRemainder x/2 := by
    rw [azimuthRemainder, div_eq_mul_inv, ← integral_mul_const]
    simp_rw [mul_assoc]
    apply integral_mono_on zero_le_one (hc₁.intervalIntegrable 0 1) (hc₂.intervalIntegrable 0 1)
    intro v hv
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sub_nonneg.mpr hv.2) _)
    calc
      _ ≤ Real.cosh (v*x) := by
        apply Real.cosh_le_cosh.mpr
        rw [abs_of_nonneg (mul_nonneg hw hv.1), abs_of_nonneg (mul_nonneg hv.1 hx), mul_comm v x]
        exact mul_le_mul_of_nonneg_right hwx hv.1
      _ ≤ _ := by
        rw [Real.cosh_eq]
        linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hv.1 hx))]
  rw [hwcosh, cosh_fourth_remainder w]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ w^4/6))).trans ?_
  unfold w
  rw [mul_pow, mul_pow, sq_abs, show |z|^4 = z^4 by rw [pow_mul _ 2 2, sq_abs, ← pow_mul]]
  apply le_of_eq
  ring

theorem azimuthExp_le_quartic {x : ℝ} (hx : 0 ≤ x) :
    azimuthExp x ≤ 1+x^2/4+x^4/32*azimuthRemainder x := by
  rw [azimuthExp_eq_cosh]
  have h : azimuthAverage (fun z => Real.cosh (x*z)) ≤
      azimuthAverage (fun z => 1+x^2/2*z^2+(x^4/12*azimuthRemainder x)*z^4) := by
    apply azimuthAverage_mono (by fun_prop) (by fun_prop)
    intro z hz
    exact cosh_azimuth_bound hx (abs_le.mpr hz)
  refine h.trans_eq ?_
  rw [azimuthAverage_add (by fun_prop) (by fun_prop), azimuthAverage_add (by fun_prop) (by fun_prop),
    azimuthAverage_const, azimuthAverage_const_mul, azimuthAverage_const_mul,
    azimuthAverage_sq, azimuthAverage_four]
  ring

private theorem z_sinh_le {x z : ℝ} (hx : 0 ≤ x) (hz : |z| ≤ 1) :
    z*Real.sinh (x*z) ≤ x*Real.cosh x*z^2 := by
  let w := x*|z|
  have hw : 0 ≤ w := mul_nonneg hx (abs_nonneg _)
  have hwx : w ≤ x := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hz hx
  have hs : Real.sinh w ≤ w*Real.cosh x := by
    have he := integral_eq_sub_of_hasDerivAt (fun u _ => Real.hasDerivAt_sinh u)
      (Real.continuous_cosh.intervalIntegrable 0 w)
    rw [Real.sinh_zero, sub_zero] at he
    rw [← he, ← show (∫ u in (0:ℝ)..w, Real.cosh x) = w*Real.cosh x by
      rw [integral_const, smul_eq_mul, sub_zero]]
    apply integral_mono_on hw (Real.continuous_cosh.intervalIntegrable 0 w) (continuous_const.intervalIntegrable 0 w)
    intro u hu
    exact Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hu.1, abs_of_nonneg hx]; exact hu.2.trans hwx)
  have he : z*Real.sinh (x*z) = |z| * Real.sinh w := by
    by_cases hz₀ : 0 ≤ z
    · simp [w, abs_of_nonneg hz₀]
    · simp [w, abs_of_neg (lt_of_not_ge hz₀), mul_neg, Real.sinh_neg]
  rw [he]
  refine (mul_le_mul_of_nonneg_left hs (abs_nonneg z)).trans_eq ?_
  calc
    _ = x*Real.cosh x * |z|^2 := by unfold w; ring
    _ = _ := by rw [sq_abs]

theorem azimuthExpWeighted_le {x : ℝ} (hx : 0 ≤ x) : azimuthExpWeighted x ≤ (x/2)*Real.cosh x := by
  rw [azimuthExpWeighted_eq_sinh]
  have h : azimuthAverage (fun z => z*Real.sinh (x*z)) ≤
      azimuthAverage (fun z => (x*Real.cosh x)*z^2) := by
    apply azimuthAverage_mono (by fun_prop) (by fun_prop)
    intro z hz
    exact z_sinh_le hx (abs_le.mpr hz)
  refine h.trans_eq ?_
  rw [azimuthAverage_const_mul, azimuthAverage_sq]
  ring

end TP144.Qu

#print axioms TP144.Qu.azimuthExp_le_quartic
#print axioms TP144.Qu.azimuthExpWeighted_le
