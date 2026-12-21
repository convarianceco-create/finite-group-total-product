module

public import Proof.WGSpinSquareBias
public import Proof.WGSpinSimplex

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The exact tetrahedral bias as a three-variable polynomial moment. -/
noncomputable section
namespace TP144.Qu
open MvPolynomial Polar

private def coordinateProduct : Forms := X 0 * X 1 * X 2 * X 3

private def octicSquares : Forms :=
  ((X 0 + X 1 - X 2 - X 3)^2 - 4*X 0*X 1 - 4*X 2*X 3)^2 - 64*coordinateProduct

private def squaredLetters (r : ℕ) : Forms := coordinateProduct^r * octicSquares^(2*r)

private theorem squaredLetters_homogeneous (r : ℕ) : (squaredLetters r).IsHomogeneous (12*r) := by
  have h₀ := isHomogeneous_X ℂ (0 : Fin 4)
  have h₁ := isHomogeneous_X ℂ (1 : Fin 4)
  have h₂ := isHomogeneous_X ℂ (2 : Fin 4)
  have h₃ := isHomogeneous_X ℂ (3 : Fin 4)
  have hp : coordinateProduct.IsHomogeneous 4 := ((h₀.mul h₁).mul h₂).mul h₃
  have hc (c : ℂ) (i j : Fin 4) : (C c * X i * X j : Forms).IsHomogeneous 2 :=
    ((isHomogeneous_X ℂ i).C_mul c).mul (isHomogeneous_X ℂ j)
  have ho : octicSquares.IsHomogeneous 4 := by
    have h := ((((h₀.add h₁).sub h₂).sub h₃).pow 2).sub (hc 4 0 1) |>.sub (hc 4 2 3)
    simpa only [octicSquares, map_ofNat] using (h.pow 2).sub (hp.C_mul 64)
  simpa only [squaredLetters, show 4*r+4*(2*r) = 12*r by omega] using (hp.pow r).mul (ho.pow (2*r))

private theorem block_power_eq (r : ℕ) : block (X 0) (X 1) (X 2) (X 3)^(2*r) =
    C ((16 : ℂ)^(2*r)) * expand 2 (squaredLetters r) := by
  have hp : (prod4 (X 0) (X 1) (X 2) (X 3))^2 = expand 2 coordinateProduct := by
    simp [prod4, coordinateProduct, mul_pow]
  have ho : octic (X 0) (X 1) (X 2) (X 3) = expand 2 octicSquares := by
    simp only [octic, octicSquares, coordinateProduct, map_sub, map_add, map_pow, expand_X, map_mul, map_ofNat]
    ring
  have hn : (-16 : Forms)^(2*r) = C ((16 : ℂ)^(2*r)) := by
    rw [(even_two_mul r).neg_pow, map_pow, map_ofNat]
  rw [block, mul_pow, mul_pow, hn, pow_mul (prod4 (X 0) (X 1) (X 2) (X 3)) 2 r, hp, ho,
    mul_assoc, ← map_pow, ← map_pow, ← map_mul]
  rfl

def tetraFactor : SquarePoly := (1-pairwise)^2 + 4*triple

def tetraDerivative : SquarePoly := 4*(1-pairwise) + 8*triple

def tetraMomentPolynomial (r : ℕ) : SquarePoly :=
  triple^r * tetraFactor^(2*r-1) * ((1+22*(r : SquarePoly))*tetraFactor - 2*r*tetraDerivative)

private abbrev ontoSimplex := simplexSubst.comp squareDirection

@[local simp] private theorem ontoSimplex_X_zero : ontoSimplex (X 0) = 1 := by simp [ontoSimplex]
@[local simp] private theorem ontoSimplex_X_one : ontoSimplex (X 1) = -X 0 := by
  exact (congrArg simplexSubst (squareDirection_X_succ 0)).trans (by simp)
@[local simp] private theorem ontoSimplex_X_two : ontoSimplex (X 2) = -X 1 := by
  exact (congrArg simplexSubst (squareDirection_X_succ 1)).trans (by simp)
@[local simp] private theorem ontoSimplex_X_three : ontoSimplex (X 3) = -(1-X 0-X 1) := by
  exact (congrArg simplexSubst (squareDirection_X_succ 2)).trans (by simp)

private theorem ontoSimplex_product : ontoSimplex coordinateProduct = -simplexSubst triple := by
  simp only [coordinateProduct, triple, map_mul, ontoSimplex_X_zero, ontoSimplex_X_one,
    ontoSimplex_X_two, ontoSimplex_X_three, simplexSubst_X_zero, simplexSubst_X_one, simplexSubst_X_two]
  ring

private theorem ontoSimplex_octic : ontoSimplex octicSquares = 16 * simplexSubst tetraFactor := by
  simp only [octicSquares, tetraFactor, pairwise, triple, map_mul, map_sub, map_add, map_pow,
    map_one, map_ofNat, ontoSimplex_product, ontoSimplex_X_zero, ontoSimplex_X_one,
    ontoSimplex_X_two, ontoSimplex_X_three, simplexSubst_X_zero, simplexSubst_X_one, simplexSubst_X_two]
  ring

private theorem ontoSimplex_octic_deriv : ontoSimplex (pderiv 0 octicSquares) =
    8 * simplexSubst tetraDerivative := by
  have hc (n : ℕ) : pderiv (0 : Fin 4) (n : Forms) = 0 := by rw [← map_natCast C, pderiv_C]
  have hd : pderiv (0 : Fin 4) octicSquares =
      2*((X 0+X 1-X 2-X 3)^2-4*X 0*X 1-4*X 2*X 3) * (2*(X 0+X 1-X 2-X 3)-4*X 1) -
        64*X 1*X 2*X 3 := by
    simp only [octicSquares, coordinateProduct, map_sub, map_add, pderiv_mul, pderiv_pow,
      show pderiv (0 : Fin 4) (4 : Forms) = 0 from hc 4,
      show pderiv (0 : Fin 4) (64 : Forms) = 0 from hc 64, pderiv_X_self,
      pderiv_X_of_ne (show (1 : Fin 4) ≠ 0 by decide),
      pderiv_X_of_ne (show (2 : Fin 4) ≠ 0 by decide),
      pderiv_X_of_ne (show (3 : Fin 4) ≠ 0 by decide), Nat.cast_ofNat]
    norm_num
    ring
  rw [hd]
  simp only [tetraDerivative, pairwise, triple, map_mul, map_sub, map_add, map_pow, map_one, map_ofNat,
    ontoSimplex_X_zero, ontoSimplex_X_one, ontoSimplex_X_two, ontoSimplex_X_three,
    simplexSubst_X_zero, simplexSubst_X_one, simplexSubst_X_two]
  ring

private theorem product_deriv_pow (r : ℕ) (hr : 0 < r) :
    X 0 * pderiv 0 (coordinateProduct^r) = (r : Forms) * coordinateProduct^r := by
  have h : X 0 * pderiv 0 coordinateProduct = coordinateProduct := by
    simp [coordinateProduct, pderiv_X, mul_assoc]
  rw [pderiv_pow]
  calc
    _ = (r : Forms) * (coordinateProduct^(r-1) * (X 0 * pderiv 0 coordinateProduct)) := by ring
    _ = _ := by rw [h, ← pow_succ, Nat.sub_add_cancel hr]

private theorem amplitude_eq (r : ℕ) (hr : 0 < r) : traceAmplitude (12*r) (squaredLetters r) =
    ((1+22*(r : Forms)) * coordinateProduct^r * octicSquares^(2*r)) -
      (4*r : Forms) * coordinateProduct^r * octicSquares^(2*r-1) * (X 0 * pderiv 0 octicSquares) := by
  rw [traceAmplitude_apply, squaredLetters, pderiv_mul, mul_add, ← mul_assoc (X 0), product_deriv_pow r hr,
    pderiv_pow]
  push_cast
  simp only [map_ofNat, map_mul, map_add, map_one, map_natCast]
  ring

private theorem amplitude_on_simplex (r : ℕ) (hr : 0 < r) :
    ontoSimplex (traceAmplitude (12*r) (squaredLetters r)) =
      C ((-1:ℂ)^r * 16^(2*r)) * simplexSubst (tetraMomentPolynomial r) := by
  rw [amplitude_eq r hr]
  simp only [tetraMomentPolynomial, map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat,
    map_one, ontoSimplex_product, ontoSimplex_octic, ontoSimplex_octic_deriv, ontoSimplex_X_zero,
    mul_pow, map_neg]
  rw [show (-simplexSubst triple)^r = (-1)^r * simplexSubst triple^r by rw [neg_pow]]
  have h₁ : (16 : SquarePoly)^(2*r) = 16^(2*r-1) * 16 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2*r)]
  have h₂ : simplexSubst tetraFactor^(2*r) = simplexSubst tetraFactor^(2*r-1) * simplexSubst tetraFactor := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2*r)]
  rw [h₁,h₂]
  ring

/-- The signed numerator for every even multiplicity, in terms of a square moment. -/
theorem answer_eq_tetra_moment (r : ℕ) (hr : 0 < r) :
    (Four.answer (2*r) : ℂ) = ((16:ℂ)^(4*r) * (2*((24*r).factorial : ℂ)) * (-1)^r) *
      moment true (tetraMomentPolynomial r) := by
  rw [Four.answer, Four.combine_val, (Four.val_iter _).1, Four.val_pow, Four.val_letters,
    show 12*(2*r) = 2*(12*r) by omega, block_power_eq, Polar.pair_comm, pair_cmul, Polar.pair_comm,
    scaledTrace_pair_square_moment _ (squaredLetters_homogeneous r),
    moment_simplexSubst (squareDirection _)]
  change _ * (_ * moment true (ontoSimplex (traceAmplitude (12*r) (squaredLetters r)))) = _
  rw [amplitude_on_simplex r hr, C_mul', map_smul, ← moment_simplexSubst]
  simp only [smul_eq_mul, show 2*(12*r) = 24*r by omega, show 4*r = 2*r+2*r by omega, pow_add (16:ℂ)]
  ring

end TP144.Qu

#print axioms TP144.Qu.answer_eq_tetra_moment
