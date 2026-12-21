module

public import Proof.WGSpinSimplexIntegral
public import Proof.WGSpinMomentTable

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! A nonnegative real simplex integral for the tetrahedral half contribution. -/
noncomputable section
namespace TP144.Qu
open MvPolynomial intervalIntegral

def simplexTriple (z y : ℝ) : ℝ := (1-y-z)*y*z

def simplexPairwise (z y : ℝ) : ℝ := (1-y-z)*y + (1-y-z)*z + y*z

def simplexTetraFactor (z y : ℝ) : ℝ := (1-simplexPairwise z y)^2 + 4*simplexTriple z y

def simplexTetraDerivative (z y : ℝ) : ℝ := 4*(1-simplexPairwise z y) + 8*simplexTriple z y

def tetraSimplexKernel (r : ℕ) (z y : ℝ) : ℝ :=
  Real.sqrt (simplexTriple z y) * simplexTriple z y^(r-1) * simplexTetraFactor z y^(2*r-1) *
    ((1+22*(r : ℝ))*simplexTetraFactor z y - 2*(r : ℝ)*simplexTetraDerivative z y)

private def tetraRemainder (r : ℕ) : SquarePoly :=
  triple^(r-1) * tetraFactor^(2*r-1) *
    ((1+22*(r : SquarePoly))*tetraFactor - 2*(r : SquarePoly)*tetraDerivative)

private theorem tetraMomentPolynomial_eq (r : ℕ) (hr : 0 < r) :
    tetraMomentPolynomial r = triple * tetraRemainder r := by
  rw [tetraRemainder, tetraMomentPolynomial, ← mul_assoc, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hr]

private theorem tetraRemainder_integrand (r : ℕ) (z y : ℝ) :
    simplexIntegrand (tetraRemainder r) z y = (tetraSimplexKernel r z y : ℂ) := by
  simp only [simplexIntegrand, tetraRemainder, tetraSimplexKernel, simplexWeight, simplexTriple,
    simplexPairwise, simplexTetraFactor, simplexTetraDerivative, triple, pairwise,
    tetraFactor, tetraDerivative, map_mul, map_add, map_sub, map_one, map_ofNat, map_natCast, map_pow,
    eval_X, simplexPoint_zero, simplexPoint_one, simplexPoint_two, Complex.ofReal_pow, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_one,
    mul_assoc]

theorem tetraMoment_eq_simplexIntegral (r : ℕ) (hr : 0 < r) :
    (tetraMoment r : ℝ) = (1:ℝ)/(2*Real.pi) *
      ∫ z in (0:ℝ)..1, ∫ y in (0:ℝ)..(1-z), tetraSimplexKernel r z y := by
  apply Complex.ofReal_injective
  push_cast
  rw [tetraMoment_correct r hr, tetraMomentPolynomial_eq r hr, moment_triple_mul_eq_simplex]
  simp_rw [tetraRemainder_integrand, integral_ofReal]

theorem tetraSimplexKernel_nonneg (r : ℕ) {z y : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y) (hxy : y ≤ 1-z) :
    0 ≤ tetraSimplexKernel r z y := by
  have hx : 0 ≤ 1-y-z := by linarith
  have hs : 0 ≤ simplexTriple z y := by unfold simplexTriple; positivity
  have hp : simplexPairwise z y ≤ 1/3 := by
    unfold simplexPairwise
    nlinarith [sq_nonneg (1-y-z-y), sq_nonneg (1-y-z-z), sq_nonneg (y-z)]
  have ha : 0 ≤ 1-simplexPairwise z y := by linarith
  have hm : 0 ≤ simplexTetraFactor z y := by unfold simplexTetraFactor; positivity
  have hb : 0 ≤ (1+22*(r : ℝ))*(1-simplexPairwise z y) - 8*(r : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (show (2:ℝ)/3 ≤ 1-simplexPairwise z y by linarith)
      (by positivity : 0 ≤ 1+22*(r : ℝ))
    linarith
  have he : 0 ≤ (1+22*(r : ℝ))*simplexTetraFactor z y - 2*(r : ℝ)*simplexTetraDerivative z y := by
    rw [show (1+22*(r : ℝ))*simplexTetraFactor z y - 2*(r : ℝ)*simplexTetraDerivative z y =
      (1-simplexPairwise z y)*((1+22*(r : ℝ))*(1-simplexPairwise z y)-8*(r : ℝ)) +
        (4+72*(r : ℝ))*simplexTriple z y by unfold simplexTetraFactor simplexTetraDerivative; ring]
    positivity
  unfold tetraSimplexKernel
  positivity

theorem tetraMoment_nonneg (r : ℕ) (hr : 0 < r) : 0 ≤ (tetraMoment r : ℝ) := by
  rw [tetraMoment_eq_simplexIntegral r hr]
  refine mul_nonneg (by positivity) (integral_nonneg zero_le_one fun z hz => ?_)
  refine integral_nonneg (sub_nonneg.mpr hz.2) fun y hy => ?_
  exact tetraSimplexKernel_nonneg r hz.1 hy.1 hy.2

theorem tetraHalfLoad_eq_simplexIntegral (r : ℕ) (hr : 0 < r) :
    (tetraHalfLoad r (tetraMoment r) : ℝ) = (3:ℝ)^(9*r)/(4*Real.pi*16^(2*r)) *
      ∫ z in (0:ℝ)..1, ∫ y in (0:ℝ)..(1-z), tetraSimplexKernel r z y := by
  unfold tetraHalfLoad
  push_cast
  rw [abs_of_nonneg (tetraMoment_nonneg r hr), tetraMoment_eq_simplexIntegral r hr]
  field_simp [Real.pi_ne_zero]
  ring

end TP144.Qu

#print axioms TP144.Qu.tetraMoment_eq_simplexIntegral
#print axioms TP144.Qu.tetraHalfLoad_eq_simplexIntegral
