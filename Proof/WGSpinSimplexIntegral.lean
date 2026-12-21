module

public import Proof.WGSpinDirectionAverage

@[expose] public section

/-! Change from nonsingular spherical coordinates to the simplex integral. -/
noncomputable section
namespace TP144.Qu
open MvPolynomial intervalIntegral

def simplexPoint (z y : ℝ) : Fin 3 → ℝ := ![1-y-z, y, z]

@[simp] theorem simplexPoint_zero (z y : ℝ) : simplexPoint z y 0 = 1-y-z := rfl
@[simp] theorem simplexPoint_one (z y : ℝ) : simplexPoint z y 1 = y := rfl
@[simp] theorem simplexPoint_two (z y : ℝ) : simplexPoint z y 2 = z := rfl

def simplexWeight (z y : ℝ) : ℝ := Real.sqrt ((1-y-z)*y*z)

def simplexIntegrand (p : SquarePoly) (z y : ℝ) : ℂ :=
  (simplexWeight z y : ℂ) * eval (fun i => (simplexPoint z y i : ℂ)) p

theorem continuous_simplexIntegrand (p : SquarePoly) : Continuous (Function.uncurry (simplexIntegrand p)) := by
  have h₁ : Continuous (fun x : ℝ × ℝ => (simplexWeight x.1 x.2 : ℂ)) := by
    unfold simplexWeight
    fun_prop
  have h₂ : Continuous (fun x : ℝ × ℝ => fun i => (simplexPoint x.1 x.2 i : ℂ)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [simplexPoint] <;> fun_prop
  exact h₁.mul ((MvPolynomial.continuous_eval p).comp h₂)

private theorem angular_to_simplex (p : SquarePoly) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    (∫ θ in (0:ℝ)..(Real.pi/2), eval (fun i => (squareSample t θ i : ℂ)) (triple*p)) =
      ((t : ℂ)/2) * ∫ y in (0:ℝ)..(1-t^2), simplexIntegrand p (t^2) y := by
  let A := 1-t^2
  let f (θ : ℝ) := A * (Real.sin θ)^2
  let df (θ : ℝ) := 2*A*Real.sin θ*Real.cos θ
  have hd (θ : ℝ) : HasDerivAt f (df θ) θ := by
    convert ((Real.hasDerivAt_sin θ).pow 2).const_mul A using 1
    simp [df, mul_comm, mul_left_comm, mul_assoc]
  have hdf : Continuous df := by unfold df; fun_prop
  have hg : Continuous (simplexIntegrand p (t^2)) := (continuous_simplexIntegrand p).uncurry_left (t^2)
  have hchange := integral_deriv_smul_comp (a:=0) (b:=Real.pi/2) (f:=f) (f':=df)
    (fun θ _ => hd θ) hdf.continuousOn hg
  rw [show f 0 = 0 by simp [f], show f (Real.pi/2) = 1-t^2 by simp [f, A]] at hchange
  rw [← hchange, ← integral_const_mul]
  apply integral_congr
  intro θ hθ
  have hπ : 0 ≤ Real.pi/2 := by positivity
  rw [Set.uIcc_of_le hπ] at hθ
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hθ.1]) hθ.2
  have hA : 0 ≤ A := by dsimp [A]; nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hx : 1-f θ-t^2 = A*(Real.cos θ)^2 := by
    dsimp [A,f]
    linear_combination -(1-t^2) * Real.sin_sq_add_cos_sq θ
  have hp : simplexPoint (t^2) (f θ) = squareSample t θ := by
    funext i
    fin_cases i
    · exact hx
    · rfl
    · rfl
  have hw : simplexWeight (t^2) (f θ) = t*A*Real.sin θ*Real.cos θ := by
    rw [simplexWeight, hx, show A*(Real.cos θ)^2 * f θ * t^2 = (t*A*Real.sin θ*Real.cos θ)^2 by
      unfold f; ring, Real.sqrt_sq (mul_nonneg (mul_nonneg (mul_nonneg ht.1 hA) hs) hc)]
  have he : eval (fun i => (squareSample t θ i : ℂ)) triple =
      ((A^2*(Real.sin θ)^2*(Real.cos θ)^2*t^2 : ℝ) : ℂ) := by
    simp only [triple, map_mul, eval_X, squareSample_zero, squareSample_one, squareSample_two,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one, A]
    ring
  change eval (fun i => (squareSample t θ i : ℂ)) (triple*p) =
    ((t : ℂ)/2) * (df θ • simplexIntegrand p (t^2) (f θ))
  rw [map_mul, he, simplexIntegrand, hp, hw, Complex.real_smul]
  simp only [df, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
  ring

theorem squareAverage_triple_mul (p : SquarePoly) :
    squareAverage (triple*p) = (1:ℂ)/(2*(Real.pi : ℂ)) *
      ∫ z in (0:ℝ)..1, ∫ y in (0:ℝ)..(1-z), simplexIntegrand p z y := by
  let g (z : ℝ) := ∫ y in (0:ℝ)..(1-z), simplexIntegrand p z y
  have hg : Continuous g := continuous_parametric_intervalIntegral_of_continuous
    (continuous_simplexIntegrand p) (by fun_prop)
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ => x^2) (2*t) t := by
    change HasDerivAt ((id : ℝ → ℝ)^2) (2*t) t
    simpa using (hasDerivAt_id t).pow 2
  have hchange := integral_deriv_smul_comp (a:=0) (b:=1)
    (fun t _ => hd t) (by fun_prop) hg
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0), one_pow, Function.comp_apply] at hchange
  have e₁ : (∫ t in (0:ℝ)..1, ∫ θ in (0:ℝ)..(Real.pi/2), eval (fun i => (squareSample t θ i : ℂ)) (triple*p)) =
      ∫ t in (0:ℝ)..1, ((t : ℂ)/2) * g (t^2) := by
    apply integral_congr
    intro t ht
    exact angular_to_simplex p (by simpa using ht)
  have e₂ : (∫ t in (0:ℝ)..1, ((t : ℂ)/2) * g (t^2)) = (1/4:ℂ) * (∫ z in (0:ℝ)..1, g z) := by
    rw [← hchange, ← integral_const_mul]
    apply integral_congr
    intro t _
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [squareAverage, e₁, e₂]
  change (2:ℂ)/(Real.pi : ℂ) * ((1/4:ℂ)*(∫ z in (0:ℝ)..1, g z)) =
    (1:ℂ)/(2*(Real.pi : ℂ)) * ∫ z in (0:ℝ)..1, g z
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hπ]
  norm_num

theorem moment_triple_mul_eq_simplex (p : SquarePoly) :
    moment true (triple*p) = (1:ℂ)/(2*(Real.pi : ℂ)) *
      ∫ z in (0:ℝ)..1, ∫ y in (0:ℝ)..(1-z), simplexIntegrand p z y := by
  rw [moment_eq_squareAverage, squareAverage_triple_mul]

end TP144.Qu

#print axioms TP144.Qu.moment_triple_mul_eq_simplex
