module

public import Proof.WGSpinDirectionIntegrals
public import Proof.WGSpinAngleMoments
public import Proof.WGSpinMomentEvaluation
public import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public section

/-! The exact moments also come from a nonsingular spherical coordinate integral. -/
noncomputable section
namespace TP144.Qu
open MvPolynomial Finset intervalIntegral

def squareSample (t θ : ℝ) : Fin 3 → ℝ :=
  ![(1-t^2)*(Real.cos θ)^2, (1-t^2)*(Real.sin θ)^2, t^2]

@[simp] theorem squareSample_zero (t θ : ℝ) : squareSample t θ 0 = (1-t^2)*(Real.cos θ)^2 := rfl
@[simp] theorem squareSample_one (t θ : ℝ) : squareSample t θ 1 = (1-t^2)*(Real.sin θ)^2 := rfl
@[simp] theorem squareSample_two (t θ : ℝ) : squareSample t θ 2 = t^2 := rfl

def squareAverage (p : SquarePoly) : ℂ :=
  (2:ℂ)/(Real.pi : ℂ) * ∫ t in (0:ℝ)..1, ∫ θ in (0:ℝ)..(Real.pi/2),
    eval (fun i => (squareSample t θ i : ℂ)) p

theorem squareSample_sum (t θ : ℝ) : ∑ i, squareSample t θ i = 1 := by
  simp only [Fin.sum_univ_three, squareSample_zero, squareSample_one, squareSample_two]
  linear_combination (1-t^2) * Real.sin_sq_add_cos_sq θ

theorem squareSample_nonneg {t : ℝ} (ht : t ∈ Set.Icc 0 1) (θ : ℝ) (i : Fin 3) :
    0 ≤ squareSample t θ i := by
  have h : 0 ≤ 1-t^2 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  fin_cases i <;> simp [squareSample] <;> positivity

private theorem continuous_sample_eval (p : SquarePoly) :
    Continuous (fun x : ℝ × ℝ => eval (fun i => (squareSample x.1 x.2 i : ℂ)) p) := by
  apply (MvPolynomial.continuous_eval p).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp [squareSample] <;> fun_prop

private theorem continuous_angular_integral (p : SquarePoly) :
    Continuous (fun t : ℝ => ∫ θ in (0:ℝ)..(Real.pi/2), eval (fun i => (squareSample t θ i : ℂ)) p) :=
  continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t θ => eval (fun i => (squareSample t θ i : ℂ)) p) (continuous_sample_eval p) _ _

set_option maxHeartbeats 1000000 in
private theorem squareAverage_add (p q : SquarePoly) : squareAverage (p+q) = squareAverage p + squareAverage q := by
  have h (t : ℝ) (f : SquarePoly) : Continuous fun θ : ℝ => eval (fun i => (squareSample t θ i : ℂ)) f := by
    exact Continuous.uncurry_left (f := fun t θ => eval (fun i => (squareSample t θ i : ℂ)) f)
      t (continuous_sample_eval f)
  have hinner : (fun t : ℝ => ∫ θ in (0:ℝ)..(Real.pi/2), eval (fun i => (squareSample t θ i : ℂ)) (p+q)) =
      fun t => (∫ θ in (0:ℝ)..(Real.pi/2), eval (fun i => (squareSample t θ i : ℂ)) p) +
        ∫ θ in (0:ℝ)..(Real.pi/2), eval (fun i => (squareSample t θ i : ℂ)) q := by
    funext t
    simp only [map_add]
    exact integral_add ((h t p).intervalIntegrable 0 (Real.pi/2)) ((h t q).intervalIntegrable 0 (Real.pi/2))
  unfold squareAverage
  rw [hinner, integral_add ((continuous_angular_integral p).intervalIntegrable 0 1)
    ((continuous_angular_integral q).intervalIntegrable 0 1), mul_add]

private theorem eval_squareSample_monomial (t θ : ℝ) (m : Fin 3 →₀ ℕ) (c : ℂ) :
    eval (fun i => (squareSample t θ i : ℂ)) (monomial m c) =
      (c * (radialKernel (m 2) (m 0+m 1) t : ℂ)) * (angularKernel (m 0) (m 1) θ : ℂ) := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp only [squareSample_zero, squareSample_one, squareSample_two, radialKernel, angularKernel,
    Complex.ofReal_mul, Complex.ofReal_pow, mul_pow, Complex.ofReal_sub, Complex.ofReal_one,
    pow_add, pow_mul]
  ring

private theorem squareAverage_monomial (m : Fin 3 →₀ ℕ) (c : ℂ) :
    squareAverage (monomial m c) = moment true (monomial m c) := by
  have hθ (t : ℝ) : (∫ θ in (0:ℝ)..(Real.pi/2), eval (fun i => (squareSample t θ i : ℂ)) (monomial m c)) =
      (c * (radialKernel (m 2) (m 0+m 1) t : ℂ)) * (angularMoment (m 0) (m 1) : ℂ) := by
    simp_rw [eval_squareSample_monomial]
    rw [integral_const_mul, angularMoment, integral_ofReal]
  unfold squareAverage
  simp_rw [hθ]
  rw [integral_mul_const, integral_const_mul, integral_ofReal]
  change _ * ((c * (radialMoment (m 2) (m 0+m 1) : ℂ)) * (angularMoment (m 0) (m 1) : ℂ)) = _
  rw [radialMoment_eq, angularMoment_eq, moment_monomial, ite_eq_left rfl,
    momentWeight, Fin.prod_univ_three, Finsupp.degree_eq_sum, Fin.sum_univ_three,
    show m 2+(m 0+m 1) = m 0+m 1+m 2 by omega]
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hf : ((m 0+m 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hp : (oddProduct (m 0+m 1+m 2+1) : ℂ) ≠ 0 := by exact_mod_cast (oddProduct_pos _).ne'
  field_simp [hπ, hf, hp]

theorem moment_eq_squareAverage (p : SquarePoly) : moment true p = squareAverage p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, squareAverage_add, hp, hq]
  | monomial m c => exact (squareAverage_monomial m c).symm

theorem tetraMoment_eq_squareAverage (r : ℕ) (hr : 0 < r) :
    (tetraMoment r : ℂ) = squareAverage (tetraMomentPolynomial r) := by
  rw [tetraMoment_correct r hr, moment_eq_squareAverage]

end TP144.Qu

#print axioms TP144.Qu.moment_eq_squareAverage
#print axioms TP144.Qu.tetraMoment_eq_squareAverage
