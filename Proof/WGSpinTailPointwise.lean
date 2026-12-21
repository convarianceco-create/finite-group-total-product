module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Pointwise radial estimates for the tetrahedral tail integral. -/
noncomputable section
namespace TP144.Qu

def radialP (t z : ℝ) : ℝ := 1-3*t^2+2*t^3*z

def radialD (t z : ℝ) : ℝ := 1+t^3*z/2+3*t^4/16

def radialL (t z : ℝ) : ℝ := Real.sqrt (radialP t z)*radialD t z

def tailU (Q : ℕ) (t : ℝ) : ℝ := (3/2:ℝ)*Q*t^2

def tailX (Q : ℕ) (t : ℝ) : ℝ := tailU Q t * t * (1+2*t^2)

def tailY (Q : ℕ) (t : ℝ) : ℝ := (11/8:ℝ)*tailU Q t*t^2

private theorem radialD_pos {t z : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hz : -1 ≤ z) :
    0 < radialD t z := by
  have h₁ : t^3 ≤ 1 := pow_le_one₀ ht ht₁
  have h₂ := mul_le_mul_of_nonneg_left hz (pow_nonneg ht 3)
  unfold radialD
  linarith [pow_nonneg ht 4]

theorem radialL_exterior {t z : ℝ} (ht : (1:ℝ)/2 ≤ t) (ht₁ : t ≤ 1)
    (hz₀ : -1 ≤ z) (hz₁ : z ≤ 1) : radialL t z ≤ 19/25 := by
  have ht₀ : 0 ≤ t := by linarith
  have hz := mul_le_mul_of_nonneg_left hz₁ (pow_nonneg ht₀ 3)
  have hP : radialP t z ≤ radialP t 1 := by unfold radialP; linarith
  have hD : radialD t z ≤ radialD t 1 := by unfold radialD; linarith
  have hfirst : radialL t z ≤ radialL t 1 :=
    mul_le_mul (Real.sqrt_le_sqrt hP) hD (radialD_pos ht₀ ht₁ hz₀).le (Real.sqrt_nonneg _)
  let s := t-1/2
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have hs₁ : s ≤ 1/2 := by dsimp [s]; linarith
  have hrewrite : radialL t 1 = (1-t)*Real.sqrt (1+2*t)*radialD t 1 := by
    rw [radialL, show radialP t 1 = (1-t)^2*(1+2*t) by unfold radialP; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr ht₁)]
  have h₁ : s^2 ≤ s/2 := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hs₁)]
  have h₂ : s^3 ≤ s/4 := by
    nlinarith [mul_le_mul_of_nonneg_left h₁ hs]
  have h₃ : s^4 ≤ s/8 := by
    nlinarith [mul_le_mul_of_nonneg_left h₂ hs]
  have hD' : radialD t 1 ≤ (275:ℝ)/256*(1+3*s/2) := by
    have he : radialD t 1 = (275:ℝ)/256+15*s/32+33*s^2/32+7*s^3/8+3*s^4/16 := by
      unfold radialD s; ring
    rw [he]
    linarith
  have hS : Real.sqrt (1+2*t) ≤ Real.sqrt 2*(1+s/2) := by
    have hS' : Real.sqrt (1+s) ≤ 1+s/2 := by
      have hsq : 1+s ≤ (1+s/2)^2 := by nlinarith [sq_nonneg s]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith))
    rw [show 1+2*t = 2*(1+s) by dsimp [s]; ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left hS' (Real.sqrt_nonneg _)
  have hb : (1-2*s)*(1+s/2)*(1+3*s/2) ≤ 1 := by
    nlinarith [sq_nonneg s, pow_nonneg hs 3]
  have hmax : radialL t 1 ≤ Real.sqrt 2*(275/512) := by
    rw [hrewrite]
    calc
      _ ≤ ((1-t)* (Real.sqrt 2*(1+s/2))) * ((275:ℝ)/256*(1+3*s/2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hS (sub_nonneg.mpr ht₁)) hD'
          (radialD_pos ht₀ ht₁ (by norm_num)).le (by positivity)
      _ = Real.sqrt 2*(275/512) * ((1-2*s)*(1+s/2)*(1+3*s/2)) := by unfold s; ring
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (by positivity)
  have hsqrt : Real.sqrt 2 ≤ 99/70 := by
    have hh : (2:ℝ) ≤ (99/70)^2 := by norm_num
    exact (Real.sqrt_le_sqrt hh).trans_eq (Real.sqrt_sq (by norm_num))
  exact hfirst.trans (hmax.trans (by linarith))

private theorem log_one_sub_le_quadratic {v : ℝ} (hv : 0 ≤ v) (hv₁ : v < 1) :
    Real.log (1-v) ≤ -v-v^2/2 := by
  let f (x : ℝ) := Real.log (1-x)+x+x^2/2
  let df (x : ℝ) := -(1-x)⁻¹+1+x
  have hd (x : ℝ) (hx : x ∈ Set.Icc 0 v) : HasDerivAt f (df x) x := by
    have hp : 0 < 1-x := by linarith [hx.2]
    have hlog := (Real.hasDerivAt_log hp.ne').comp x ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x))
    have h := (hlog.add (hasDerivAt_id x)).add (((hasDerivAt_id x).pow 2).div_const 2)
    convert h using 1
    · rfl
    · simp [df]
  have hanti : AntitoneOn f (Set.Icc 0 v) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := df) (convex_Icc _ _)
    · exact (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    · exact fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      have h : x ∈ Set.Icc 0 v := interior_subset hx
      have hp : 0 < 1-x := by linarith [h.2]
      have hmul : 1+x ≤ 1/(1-x) := (le_div_iff₀ hp).mpr (by nlinarith [sq_nonneg x])
      dsimp [df]
      rw [← one_div]
      linarith
  have he : f v ≤ f 0 := hanti ⟨le_rfl,hv⟩ ⟨hv,le_rfl⟩ hv
  dsimp [f] at he
  norm_num at he
  linarith

theorem tailX_sub_tailY (Q : ℕ) {t : ℝ} (ht : t ≤ 1/2) :
    tailX Q t - tailY Q t ≤ (13/32:ℝ)*tailU Q t := by
  have h : 0 ≤ (1/2-t)*(2*t^2-3*t/8+13/16) := by
    exact mul_nonneg (sub_nonneg.mpr ht) (by nlinarith [sq_nonneg t])
  have hu : 0 ≤ tailU Q t := by unfold tailU; positivity
  have he : (13/32:ℝ)*tailU Q t - (tailX Q t - tailY Q t) =
      tailU Q t * ((1/2-t)*(2*t^2-3*t/8+13/16)) := by unfold tailX tailY; ring
  apply sub_nonneg.mp
  rw [he]
  exact mul_nonneg hu h

theorem radialL_central_pow (Q : ℕ) (hQ : 0 < Q) {t z : ℝ}
    (ht : 0 ≤ t) (ht₁ : t ≤ 1/2) (hz₀ : -1 ≤ z) (hz₁ : z ≤ 1) :
    radialL t z ^ Q ≤ Real.exp (-tailU Q t-tailY Q t+tailX Q t*z) := by
  let v := 3*t^2-2*t^3*z
  have ht₂ : 2*t^3 ≤ t^2 := by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht₁)]
  have ht₄ : 4*t^2 ≤ 1 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht₁)]
  have hzL := mul_le_mul_of_nonneg_left hz₀ (by positivity : 0 ≤ 2*t^3)
  have hzU := mul_le_mul_of_nonneg_left hz₁ (by positivity : 0 ≤ 2*t^3)
  have hv : 0 ≤ v := by dsimp [v]; nlinarith [sq_nonneg t]
  have hv₁ : v ≤ 1 := by dsimp [v]; linarith
  have hD : 0 < radialD t z := radialD_pos ht (by linarith) hz₀
  have hP : radialP t z = 1-v := by unfold radialP v; ring
  by_cases he : v = 1
  · rw [radialL, hP, he, sub_self, Real.sqrt_zero, zero_mul, zero_pow hQ.ne']
    exact (Real.exp_pos _).le
  have hv' : v < 1 := lt_of_le_of_ne hv₁ he
  have hp : 0 < radialP t z := by rw [hP]; linarith
  have hL : 0 < radialL t z := mul_pos (Real.sqrt_pos.2 hp) hD
  have hlog : Real.log (radialL t z) = Real.log (1-v)/2 + Real.log (radialD t z) := by
    rw [radialL, Real.log_mul (Real.sqrt_pos.2 hp).ne' hD.ne', Real.log_sqrt hp.le, hP]
  have hb := add_le_add (div_le_div_of_nonneg_right (log_one_sub_le_quadratic hv hv') (by norm_num : (0:ℝ) ≤ 2))
    (Real.log_le_sub_one_of_pos hD)
  have hc : (Q : ℝ) * Real.log (radialL t z) ≤ -tailU Q t-tailY Q t+tailX Q t*z := by
    rw [hlog]
    refine (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg Q)).trans ?_
    calc
      _ = -tailU Q t-tailY Q t+tailX Q t*z-(Q:ℝ)*t^6*z^2 := by unfold radialD tailX tailY tailU v; ring
      _ ≤ _ := sub_le_self _ (by positivity)
  have hex := Real.exp_le_exp.mpr hc
  rw [Real.exp_nat_mul, Real.exp_log hL] at hex
  exact hex

end TP144.Qu

#print axioms TP144.Qu.radialL_exterior
#print axioms TP144.Qu.tailX_sub_tailY
#print axioms TP144.Qu.radialL_central_pow
