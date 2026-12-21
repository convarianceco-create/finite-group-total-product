module

public import Proof.WGDirectionMoments
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.PowerSeries.WellKnown

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Diagonal coefficients of homogeneous matrix substitution from unit-direction moments. -/

noncomputable section
open Finset MvPolynomial
open scoped ComplexConjugate

namespace TotalProduct.DirectionMoments

variable {d : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]

local notation "I" => Fin (d+1)

def row (B : Matrix I I R) (i : I) : MvPolynomial I R := ∑ j, C (B i j) * X j

private def evalCols (u : I → ℂ) : MvPolynomial I R →+* R :=
  eval₂Hom (RingHom.id R) (fun i => algebraMap ℂ R (u i))

def quadratic (B : Matrix I I R) (u : I → ℂ) : R := ∑ i, conj (u i) • evalCols u (row B i)

private def rowPower (B : Matrix I I R) (a : I →₀ ℕ) : MvPolynomial I R := ∏ i, row B i ^ a i

private def allOnes (d k : ℕ) : MvPolynomial (Fin (d+1)) ℂ := (∑ i, X i)^k

/-- Trace of homogeneous substitution in monomial coordinates. -/
def diagonalSum (B : Matrix I I R) (k : ℕ) : R :=
  ∑ a ∈ (allOnes d k).support, (rowPower B a).coeff a

omit [Algebra ℂ R] in
theorem map_diagonalSum {S : Type*} [CommRing S] (f : R →+* S) (B : Matrix I I R) (k : ℕ) :
    f (diagonalSum B k) = diagonalSum (B.map f) k := by
  simp only [diagonalSum, map_sum, ← coeff_map, rowPower, row, map_prod, map_pow,
    map_mul, map_C, map_X, Matrix.map_apply]

private def evalScaled (φ : R →ₗ[ℂ] ℂ) (P : MvPolynomial I R) (a : I →₀ ℕ) (u : I → ℂ) : ℂ :=
  φ ((∏ i, conj (u i)^a i) • evalCols u P)

private theorem scaled_expansion (φ : R →ₗ[ℂ] ℂ) (P : MvPolynomial I R) (a : I →₀ ℕ) (u : I → ℂ) :
    evalScaled φ P a u = ∑ b ∈ P.support, φ (P.coeff b) * ∏ i, conj (u i)^a i * u i^b i := by
  rw [evalScaled]
  conv_lhs => rw [P.as_sum]
  simp only [map_sum, smul_sum]
  apply sum_congr rfl
  intro b _
  rw [evalCols, eval₂Hom_monomial, RingHom.id_apply, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [← map_pow, ← map_prod]
  rw [mul_comm (P.coeff b), ← Algebra.smul_def, ← mul_smul, LinearMap.map_smul, smul_eq_mul]
  simp only [map_prod, map_pow]
  rw [← prod_mul_distrib, mul_comm]

private theorem continuous_scaled (φ : R →ₗ[ℂ] ℂ) (P : MvPolynomial I R) (a : I →₀ ℕ) :
    Continuous (evalScaled φ P a) := by
  change Continuous fun u => evalScaled φ P a u
  simp_rw [scaled_expansion]
  exact continuous_finsetSum _ fun b _ => (continuous_finsetProd _ fun i _ =>
    ((Complex.continuous_conj.comp (continuous_apply i)).pow _).mul ((continuous_apply i).pow _)).const_mul _

omit [Algebra ℂ R] in
private theorem sum_degree (P : MvPolynomial I R) (k : ℕ) (hP : P.IsHomogeneous k)
    (a : I →₀ ℕ) (ha : a ∈ P.support) : (∑ i, a i) = k := by
  rw [← Finsupp.sum_fintype a (fun _ m => m) (fun _ => rfl)]
  exact (hP.degree_eq_sum_deg_support ha).symm

private theorem avg_scaled {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (φ : R →ₗ[ℂ] ℂ) (P : MvPolynomial I R) (k : ℕ) (a : I →₀ ℕ)
    (hN : k < N) (ha : (∑ i, a i) = k) (hP : P.IsHomogeneous k) :
    avg d N ζ (evalScaled φ P a) =
      ((d.factorial : ℂ) * (∏ i, ((a i).factorial : ℂ)) / (k+d).factorial) * φ (P.coeff a) := by
  change avg d N ζ (fun u => evalScaled φ P a u) = _
  simp_rw [scaled_expansion]
  rw [avg_sum]
  · simp_rw [avg_const_mul]
    have hterm (b : I →₀ ℕ) (hb : b ∈ P.support) :
        avg d N ζ (fun u => ∏ i, conj (u i)^a i * u i^b i) =
          if b = a then (d.factorial : ℂ) * (∏ i, ((a i).factorial : ℂ)) / (k+d).factorial else 0 := by
      have exp_lt (c : I →₀ ℕ) (hc : (∑ i, c i) = k) (i : I) : c i < N :=
        ((single_le_sum (f := fun j => c j) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hc).trans_lt hN
      rw [avg_monomial hζ (fun i => a i) (fun i => b i) (exp_lt a ha) (exp_lt b (sum_degree P k hP b hb)), ha]
      by_cases h : b = a
      · subst b; simp
      · rw [ite_eq_right h, ite_eq_right (fun he => h (Finsupp.ext (congrFun he.symm)))]
    rw [sum_congr rfl (fun b hb => congrArg (fun z : ℂ => φ (P.coeff b) * z) (hterm b hb)), sum_eq_single a]
    · simp [mul_comm]
    · intro b _ hb; simp [hb]
    · intro hm; rw [notMem_support_iff.mp hm, map_zero, zero_mul]
  · intro b _
    exact (continuous_finsetProd _ fun i _ =>
      ((Complex.continuous_conj.comp (continuous_apply i)).pow _).mul ((continuous_apply i).pow _)).const_mul _

omit [Algebra ℂ R] in
private theorem rowPower_homogeneous (B : Matrix I I R) (a : I →₀ ℕ) :
    (rowPower B a).IsHomogeneous (∑ i, a i) := by
  apply IsHomogeneous.prod
  intro i _
  have h : (row B i).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X (B i j) j
  simpa using h.pow (a i)

private theorem quadratic_expansion (B : Matrix I I R) (φ : R →ₗ[ℂ] ℂ) (k : ℕ) (u : I → ℂ) :
    φ (quadratic B u ^ k) = ∑ a ∈ (allOnes d k).support, ((allOnes d k).coeff a) *
      evalScaled φ (rowPower B a) a u := by
  let E : MvPolynomial I ℂ →+* R := eval₂Hom (algebraMap ℂ R) (fun i => conj (u i) • evalCols u (row B i))
  have he : E (allOnes d k) = quadratic B u ^ k := by simp [E, allOnes, quadratic]
  rw [← he]
  conv_lhs => rw [(allOnes d k).as_sum]
  simp only [map_sum]
  apply sum_congr rfl
  intro a _
  rw [show E (monomial a ((allOnes d k).coeff a)) =
      algebraMap ℂ R ((allOnes d k).coeff a) * ∏ i, (conj (u i) • evalCols u (row B i))^a i by
    dsimp only [E]
    rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]]
  simp only [evalScaled, rowPower, map_prod, map_pow, Algebra.smul_def, mul_pow, prod_mul_distrib]
  rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]

theorem continuous_quadratic_pow (B : Matrix I I R) (φ : R →ₗ[ℂ] ℂ) (k : ℕ) :
    Continuous fun u => φ (quadratic B u ^ k) := by
  simp_rw [quadratic_expansion B φ k]
  exact continuous_finsetSum _ fun a _ => (continuous_scaled φ (rowPower B a) a).const_mul _

private theorem normalization (k : ℕ) (a : I →₀ ℕ) (ha : a ∈ (allOnes d k).support) :
    ((k+d).choose d : ℂ) * (allOnes d k).coeff a *
      ((d.factorial : ℂ) * (∏ i, ((a i).factorial : ℂ)) / (k+d).factorial) = 1 := by
  have hsm : a.sum (fun _ m => m) = k := by
    by_contra h
    exact (mem_support_iff.mp ha) (by simp [allOnes, coeff_sum_X_pow_of_fintype, h])
  have hs : (∑ i, a i) = k := (Finsupp.sum_fintype a _ (fun _ => rfl)).symm.trans hsm
  rw [allOnes, coeff_sum_X_pow_of_fintype, ite_eq_left hsm]
  have hm : (∏ i, ((a i).factorial : ℂ)) * (a.multinomial : ℂ) = (k.factorial : ℂ) := by
    rw [Finsupp.multinomial_eq_of_support_subset (subset_univ a.support)]
    have h := Nat.multinomial_spec (s := univ) (f := fun i => a i)
    rw [hs] at h
    exact_mod_cast h
  have hc : ((k+d).choose d : ℂ) * k.factorial * d.factorial = (k+d).factorial := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial k d
  calc
    _ = ((k+d).choose d : ℂ) * ((∏ i, ((a i).factorial : ℂ)) * (a.multinomial : ℂ)) *
        d.factorial / (k+d).factorial := by ring
    _ = 1 := by rw [hm, hc, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

/-- Averaging the kth directional power recovers the trace of homogeneous substitution. -/
theorem avg_quadratic_pow {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (B : Matrix I I R)
    (φ : R →ₗ[ℂ] ℂ) (k : ℕ) (hN : k < N) :
    ((k+d).choose d : ℂ) * avg d N ζ (fun u => φ (quadratic B u ^ k)) = φ (diagonalSum B k) := by
  simp_rw [quadratic_expansion B φ k]
  rw [avg_sum d N ζ _ _ (fun a _ => (continuous_scaled φ (rowPower B a) a).const_mul _)]
  simp_rw [avg_const_mul]
  rw [mul_sum, diagonalSum, map_sum]
  apply sum_congr rfl
  intro a ha
  have hsum : (∑ i, a i) = k := by
    apply sum_degree _ k _ a ha
    simpa [allOnes] using (IsHomogeneous.sum univ (fun i : I => X i : I → MvPolynomial I ℂ)
      1 (fun i _ => isHomogeneous_X ℂ i)).pow k
  rw [avg_scaled hζ φ (rowPower B a) k a hN hsum (hsum ▸ rowPower_homogeneous B a),
    ← mul_assoc, ← mul_assoc, normalization k a ha, one_mul]

private theorem mem_allOnes_support (k : ℕ) (a : I →₀ ℕ) :
    a ∈ (allOnes d k).support ↔ (∑ i, a i) = k := by
  rw [mem_support_iff, allOnes, coeff_sum_X_pow_of_fintype,
    Finsupp.sum_fintype a (fun _ m => m) (fun _ => rfl)]
  by_cases h : (∑ i, a i) = k
  · simpa [h, Finsupp.multinomial_eq] using (Nat.multinomial_pos (s := a.support) (f := a)).ne'
  · simp [h]

private def substitution (B : Matrix I I R) : MvPolynomial I R →ₐ[R] MvPolynomial I R := bind₁ (row B)

omit [Algebra ℂ R] in
private theorem substitution_monomial (B : Matrix I I R) (a : I →₀ ℕ) (c : R) :
    substitution B (monomial a c) = C c * rowPower B a := by
  unfold substitution rowPower
  rw [bind₁_monomial]
  exact congrArg (C c * ·) (Finsupp.prod_fintype a (fun i m => row B i ^ m) (fun _ => pow_zero _))

omit [Algebra ℂ R] in
private theorem substitution_row (A B : Matrix I I R) (i : I) :
    substitution A (row B i) = row (B*A) i := by
  simp only [substitution, row, map_sum, map_mul, bind₁_C_right, bind₁_X_right, Matrix.mul_apply,
    mul_sum, sum_mul, ← mul_assoc]
  exact sum_comm

omit [Algebra ℂ R] in
private theorem substitution_comp (A B : Matrix I I R) (P : MvPolynomial I R) :
    substitution A (substitution B P) = substitution (B*A) P := by
  unfold substitution
  rw [bind₁_bind₁]
  congr 2
  funext i
  exact substitution_row A B i

private abbrev MonomialIndex (d k : ℕ) := ↥(allOnes d k).support

private def substitutionMatrix (B : Matrix I I R) (k : ℕ) : Matrix (MonomialIndex d k) (MonomialIndex d k) R :=
  fun a b => (rowPower B b.1).coeff a.1

omit [Algebra ℂ R] in
private theorem rowPower_expand (B : Matrix I I R) (k : ℕ) (a : MonomialIndex d k) :
    rowPower B a.1 = ∑ b ∈ (allOnes d k).support, monomial b ((rowPower B a.1).coeff b) := by
  have hk := (mem_allOnes_support k a.1).mp a.2
  have hhom := hk ▸ rowPower_homogeneous B a.1
  conv_lhs => rw [(rowPower B a.1).as_sum]
  apply sum_subset (fun b hb => (mem_allOnes_support k b).mpr (sum_degree _ _ hhom _ hb))
  intro b _ hb
  rw [notMem_support_iff.mp hb, monomial_zero]

omit [Algebra ℂ R] in
private theorem substitutionMatrix_mul (A B : Matrix I I R) (k : ℕ) :
    substitutionMatrix (B*A) k = substitutionMatrix A k * substitutionMatrix B k := by
  classical
  ext a b : 1
  have he : rowPower (B*A) b.1 = substitution A (rowPower B b.1) := by
    have h := substitution_comp A B (monomial b.1 (1 : R))
    simpa [substitution_monomial] using h.symm
  simp only [substitutionMatrix, Matrix.mul_apply, he]
  nth_rw 1 [rowPower_expand B k b]
  rw [map_sum, coeff_sum]
  simp only [substitution_monomial, coeff_C_mul]
  rw [← sum_attach]
  exact sum_congr rfl fun c _ => mul_comm _ _

omit [Algebra ℂ R] in
private theorem substitutionMatrix_one (k : ℕ) :
    substitutionMatrix (1 : Matrix I I R) k = 1 := by
  classical
  have hrow (i : I) : row (1 : Matrix I I R) i = X i := by
    rw [row, sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  have hpow (a : I →₀ ℕ) : rowPower (1 : Matrix I I R) a = monomial a 1 := by
    rw [rowPower, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [hrow, map_one, one_mul]
  ext a b : 1
  simp only [substitutionMatrix, hpow, coeff_monomial, Matrix.one_apply, Subtype.ext_iff, eq_comm]

omit [Algebra ℂ R] in
private theorem trace_substitutionMatrix (B : Matrix I I R) (k : ℕ) :
    (substitutionMatrix B k).trace = diagonalSum B k := by
  unfold Matrix.trace diagonalSum
  rw [← sum_attach (s := (allOnes d k).support)]
  rfl

omit [Algebra ℂ R] in
/-- The diagonal sum used in the spherical moment identity is similarity invariant. -/
theorem diagonalSum_conjugate (U B V : Matrix I I R) (h : V*U = 1) (k : ℕ) :
    diagonalSum (U*B*V) k = diagonalSum B k := by
  rw [← trace_substitutionMatrix, ← trace_substitutionMatrix, substitutionMatrix_mul, substitutionMatrix_mul,
    ← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, ← substitutionMatrix_mul, h, substitutionMatrix_one, one_mul]

omit [Algebra ℂ R] in
theorem diagonalSum_diagonal (x : I → R) (k : ℕ) :
    diagonalSum (Matrix.diagonal x) k = ∑ a ∈ (allOnes d k).support, ∏ i, (x i)^a i := by
  classical
  have hrow (i : I) : row (Matrix.diagonal x) i = C (x i) * X i := by
    rw [row, sum_eq_single i]
    · simp
    · intro j _ hj; simp [Matrix.diagonal_apply_ne _ (Ne.symm hj)]
    · simp
  unfold diagonalSum rowPower
  apply sum_congr rfl
  intro a _
  simp only [hrow, mul_pow, ← map_pow, prod_mul_distrib, ← map_prod]
  rw [← Finsupp.prod_fintype a (fun i m => (X i : MvPolynomial I R)^m) (fun _ => pow_zero _),
    ← monomial_eq, coeff_monomial, ite_eq_left rfl]

omit [Algebra ℂ R] in
private theorem diagonal_series_product (x : I → R) :
    PowerSeries.mk (diagonalSum (Matrix.diagonal x)) = ∏ i, PowerSeries.mk (fun k => x i ^ k) := by
  ext k
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_prod, diagonalSum_diagonal]
  simp only [PowerSeries.coeff_mk]
  have he : (allOnes d k).support = finsuppAntidiag (univ : Finset I) k := by
    ext a
    rw [mem_allOnes_support, mem_finsuppAntidiag]
    simp
  rw [he]

omit [Algebra ℂ R] in
private theorem geometric_factor (x : R) :
    (1 - PowerSeries.C x * PowerSeries.X) * PowerSeries.mk (fun k => x^k) = 1 := by
  have h := congrArg (PowerSeries.rescale x) (PowerSeries.mk_one_mul_one_sub_eq_one R)
  simpa [PowerSeries.rescale_mk, PowerSeries.rescale_X, mul_comm] using h

omit [Algebra ℂ R] in
/-- For a diagonal matrix, the homogeneous traces generate the reciprocal of
the product of its characteristic factors. -/
theorem diagonal_series_inverse (x : I → R) :
    (∏ i, (1 - PowerSeries.C (x i) * PowerSeries.X)) *
      PowerSeries.mk (diagonalSum (Matrix.diagonal x)) = 1 := by
  rw [diagonal_series_product, ← prod_mul_distrib]
  exact prod_eq_one fun i _ => geometric_factor (x i)

omit [Algebra ℂ R] in
/-- Multiplying by the trace of the diagonal adjugate gives the trace-power series. -/
theorem diagonal_series_trace (x : I → R) :
    (∑ i, ∏ j ∈ (univ : Finset I).erase i, (1 - PowerSeries.C (x j) * PowerSeries.X)) *
      PowerSeries.mk (diagonalSum (Matrix.diagonal x)) = PowerSeries.mk (fun k => ∑ i, x i ^ k) := by
  rw [diagonal_series_product, sum_mul]
  have hi (i : I) :
      (∏ j ∈ (univ : Finset I).erase i, (1 - PowerSeries.C (x j) * PowerSeries.X)) *
        (∏ j, PowerSeries.mk (fun k => x j ^ k)) = PowerSeries.mk (fun k => x i^k) := by
    rw [← prod_erase_mul univ (fun j => PowerSeries.mk (fun k => x j ^ k)) (mem_univ i),
      ← mul_assoc, ← prod_mul_distrib]
    simp only [geometric_factor, prod_const_one, one_mul]
  simp_rw [hi]
  ext k
  simp only [map_sum, PowerSeries.coeff_mk]

end TotalProduct.DirectionMoments

#print axioms TotalProduct.DirectionMoments.avg_quadratic_pow
#print axioms TotalProduct.DirectionMoments.diagonalSum_conjugate
#print axioms TotalProduct.DirectionMoments.diagonal_series_inverse
#print axioms TotalProduct.DirectionMoments.diagonal_series_trace
