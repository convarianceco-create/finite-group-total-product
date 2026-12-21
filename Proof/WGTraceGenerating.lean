module

public import Proof.WGDirectionTrace
public import Proof.WGHermitianPolynomial
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The trace-power identity for homogeneous substitution in arbitrary dimension. -/

noncomputable section
open Finset

namespace TotalProduct.DirectionMoments

variable {d : ℕ} {R : Type*} [CommRing R]

local notation "I" => Fin (d+1)

def seriesMatrix (B : Matrix I I R) : Matrix I I (PowerSeries R) :=
  1 - (PowerSeries.X : PowerSeries R) • (PowerSeries.C : R →+* PowerSeries R).mapMatrix B

private def traceSeries (B : Matrix I I R) : PowerSeries R := PowerSeries.mk (fun k => (B^k).trace)

private def adjSeries (B : Matrix I I R) : PowerSeries R := (seriesMatrix B).adjugate.trace

private def diagonalSeries (B : Matrix I I R) : PowerSeries R := PowerSeries.mk (diagonalSum B)

private theorem seriesMatrix_conjugate (U B V : Matrix I I R) (h : U*V = 1) :
    seriesMatrix (U*B*V) = (PowerSeries.C : R →+* PowerSeries R).mapMatrix U * seriesMatrix B *
      (PowerSeries.C : R →+* PowerSeries R).mapMatrix V := by
  let F := (PowerSeries.C : R →+* PowerSeries R).mapMatrix (m := I)
  have he : F U * F V = 1 := by rw [← map_mul, h, map_one]
  change 1 - (PowerSeries.X : PowerSeries R) • F (U*B*V) = F U * (1 - (PowerSeries.X : PowerSeries R) • F B) * F V
  rw [map_mul, map_mul, mul_sub, sub_mul, mul_one, mul_smul_comm, smul_mul_assoc, he]

private theorem adjSeries_conjugate (U B V : Matrix I I R) (hu : U*V = 1) (hv : V*U = 1) :
    adjSeries (U*B*V) = adjSeries B := by
  let F := (PowerSeries.C : R →+* PowerSeries R).mapMatrix (m := I)
  have he : F V * F U = 1 := by rw [← map_mul, hv, map_one]
  rw [adjSeries, seriesMatrix_conjugate U B V hu]
  change (F U * seriesMatrix B * F V).adjugate.trace = (seriesMatrix B).adjugate.trace
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm (Matrix.adjugate (F V) * Matrix.adjugate (seriesMatrix B)),
    ← Matrix.mul_assoc, ← Matrix.adjugate_mul_distrib, he, Matrix.adjugate_one, Matrix.one_mul]

private theorem traceSeries_conjugate (U B V : Matrix I I R) (hu : U*V = 1) (hv : V*U = 1) :
    traceSeries (U*B*V) = traceSeries B := by
  have hpow (k : ℕ) : (U*B*V)^k = U*B^k*V := by
    induction k with
    | zero => simp [hu]
    | succ k ih =>
      rw [pow_succ, pow_succ B, ih]
      calc
        _ = U * B^k * (V*U) * B * V := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hv, Matrix.mul_one, ← Matrix.mul_assoc U]
  ext k
  simp only [traceSeries, PowerSeries.coeff_mk, hpow]
  rw [Matrix.trace_mul_comm (U * B^k), ← Matrix.mul_assoc, hv, Matrix.one_mul]

private theorem seriesMatrix_diagonal (x : I → R) :
    seriesMatrix (Matrix.diagonal x) = Matrix.diagonal (fun i => 1 - PowerSeries.C (x i) * PowerSeries.X) := by
  ext i j : 1
  by_cases hij : i = j
  · subst j; simp [seriesMatrix, mul_comm]
  · simp [seriesMatrix, hij]

private theorem adjSeries_diagonal (x : I → R) : adjSeries (Matrix.diagonal x) *
    diagonalSeries (Matrix.diagonal x) = traceSeries (Matrix.diagonal x) := by
  simp only [adjSeries, seriesMatrix_diagonal, Matrix.adjugate_diagonal, Matrix.trace_diagonal,
    diagonalSeries, traceSeries, Matrix.diagonal_pow]
  exact diagonal_series_trace x

private theorem adjSeries_hermitian (B : Matrix I I ℂ) (hB : B.IsHermitian) :
    adjSeries B * diagonalSeries B = traceSeries B := by
  let U : Matrix I I ℂ := hB.eigenvectorUnitary
  let V : Matrix I I ℂ := star U
  let x : I → ℂ := RCLike.ofReal ∘ hB.eigenvalues
  have h : B = U * Matrix.diagonal x * V := by
    simpa only [U, V, x, Unitary.conjStarAlgAut_apply, Function.comp_apply] using hB.spectral_theorem
  have hu : U*V = 1 := Unitary.coe_mul_star_self hB.eigenvectorUnitary
  have hv : V*U = 1 := Unitary.coe_star_mul_self hB.eigenvectorUnitary
  rw [h, adjSeries_conjugate U _ V hu hv, traceSeries_conjugate U _ V hu hv]
  have hh : diagonalSeries (U * Matrix.diagonal x * V) = diagonalSeries (Matrix.diagonal x) := by
    unfold diagonalSeries
    congr 1
    exact funext (diagonalSum_conjugate U _ V hv)
  rw [hh]
  exact adjSeries_diagonal x

private theorem map_seriesMatrix {S : Type*} [CommRing S] (f : R →+* S) (B : Matrix I I R) :
    (PowerSeries.map f).mapMatrix (seriesMatrix B) = seriesMatrix (B.map f) := by
  ext i j : 1
  simp [seriesMatrix, Matrix.smul_apply, Matrix.one_apply, apply_ite (PowerSeries.map f)]

private theorem map_adjSeries {S : Type*} [CommRing S] (f : R →+* S) (B : Matrix I I R) :
    PowerSeries.map f (adjSeries B) = adjSeries (B.map f) := by
  rw [adjSeries, AddMonoidHom.map_trace]
  change ((PowerSeries.map f).mapMatrix (seriesMatrix B).adjugate).trace = _
  rw [RingHom.map_adjugate, map_seriesMatrix]
  rfl

private theorem map_diagonalSeries {S : Type*} [CommRing S] (f : R →+* S) (B : Matrix I I R) :
    PowerSeries.map f (diagonalSeries B) = diagonalSeries (B.map f) := by
  ext k
  simp only [PowerSeries.coeff_map, diagonalSeries, PowerSeries.coeff_mk, map_diagonalSum]

private theorem map_traceSeries {S : Type*} [CommRing S] (f : R →+* S) (B : Matrix I I R) :
    PowerSeries.map f (traceSeries B) = traceSeries (B.map f) := by
  ext k
  simp only [PowerSeries.coeff_map, traceSeries, PowerSeries.coeff_mk, AddMonoidHom.map_trace]
  exact congrArg Matrix.trace (map_pow f.mapMatrix B k)

private theorem seriesIdentity_universal (n : ℕ) :
    let B : Matrix (Fin (n+1)) (Fin (n+1)) (MvPolynomial (Fin (n+1) × Fin (n+1)) ℂ) :=
      Matrix.mvPolynomialX (Fin (n+1)) (Fin (n+1)) ℂ
    adjSeries B * diagonalSeries B = traceSeries B := by
  intro B
  apply PowerSeries.ext
  intro k
  apply polynomial_eq_of_eval_hermitian
  intro A hA
  let e : MvPolynomial (Fin (n+1) × Fin (n+1)) ℂ →+* ℂ := (MvPolynomial.aeval (fun ij => A ij.1 ij.2)).toRingHom
  have he : B.map e = A := Matrix.mvPolynomialX_mapMatrix_aeval ℂ A
  change e (PowerSeries.coeff k (adjSeries B * diagonalSeries B)) = e (PowerSeries.coeff k (traceSeries B))
  rw [← PowerSeries.coeff_map, ← PowerSeries.coeff_map, map_mul, map_adjSeries, map_diagonalSeries, map_traceSeries, he]
  exact congrArg (PowerSeries.coeff k) (adjSeries_hermitian A hA)

/-- The trace of the adjugate of `1 - XB`, multiplied by the generating
series of the homogeneous traces, is the generating series of `tr(B^k)`. -/
theorem trace_generating_identity [Algebra ℂ R] (B : Matrix I I R) :
    (seriesMatrix B).adjugate.trace * PowerSeries.mk (diagonalSum B) =
      PowerSeries.mk (fun k => (B^k).trace) := by
  let e : MvPolynomial (I × I) ℂ →+* R := (MvPolynomial.aeval (fun ij : I × I => B ij.1 ij.2)).toRingHom
  have h : (Matrix.mvPolynomialX I I ℂ).map e = B := Matrix.mvPolynomialX_mapMatrix_aeval ℂ B
  have he := congrArg (PowerSeries.map e) (seriesIdentity_universal d)
  change PowerSeries.map e (adjSeries (Matrix.mvPolynomialX I I ℂ) * diagonalSeries (Matrix.mvPolynomialX I I ℂ)) =
    PowerSeries.map e (traceSeries (Matrix.mvPolynomialX I I ℂ)) at he
  rw [map_mul, map_adjSeries, map_diagonalSeries, map_traceSeries, h] at he
  exact he

/-- The coefficient form of the trace-power identity, with the adjugate weights. -/
theorem trace_power_convolution [Algebra ℂ R] (B : Matrix I I R) (k : ℕ) :
    (B^k).trace = ∑ ij ∈ antidiagonal k,
      PowerSeries.coeff ij.1 (seriesMatrix B).adjugate.trace * diagonalSum B ij.2 := by
  have h := congrArg (PowerSeries.coeff k) (trace_generating_identity B)
  simpa only [PowerSeries.coeff_mul, PowerSeries.coeff_mk] using h.symm

private theorem seriesMatrix_coe (B : Matrix I I R) :
    (Polynomial.coeToPowerSeries.ringHom : Polynomial R →+* PowerSeries R).mapMatrix
      (1 - (Polynomial.X : Polynomial R) • (Polynomial.C : R →+* Polynomial R).mapMatrix B) = seriesMatrix B := by
  ext i j : 1
  by_cases h : i = j <;> simp [seriesMatrix, h] <;> ring

theorem detSeries_eq_charpolyRev (B : Matrix I I R) : (seriesMatrix B).det = (B.charpolyRev : PowerSeries R) := by
  rw [← seriesMatrix_coe, ← RingHom.map_det]
  rfl

private theorem diagAdj_coeff (x : I → R) (k : ℕ) :
    PowerSeries.coeff k (adjSeries (Matrix.diagonal x)) =
      ((d+1 : R) - k) * (Matrix.diagonal x).charpolyRev.coeff k := by
  let F (i : I) : Polynomial R := 1 - Polynomial.C (x i) * Polynomial.X
  let Q : Polynomial R := ∏ i, F i
  have hA : adjSeries (Matrix.diagonal x) =
      (↑(∑ i, ∏ j ∈ (univ : Finset I).erase i, F j) : PowerSeries R) := by
    change _ = (Polynomial.coeToPowerSeries.ringHom : Polynomial R →+* PowerSeries R)
      (∑ i, ∏ j ∈ (univ : Finset I).erase i, F j)
    simp only [adjSeries, seriesMatrix_diagonal, Matrix.adjugate_diagonal, Matrix.trace_diagonal, F,
      map_sum, map_prod, map_sub, map_mul, map_one, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C, Polynomial.coe_X]
  have hQ : (Matrix.diagonal x).charpolyRev = Q := by
    unfold Matrix.charpolyRev Q
    have hD : 1 - (Polynomial.X : Polynomial R) • (Matrix.diagonal x).map Polynomial.C = Matrix.diagonal F := by
      ext i j : 1
      by_cases h : i = j
      · subst j; simp [F]
      · simp [h, F]
    rw [hD, Matrix.det_diagonal]
  have hconst : (∑ _ : I, Q) = Polynomial.C (d+1 : R) * Q := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_succ, map_natCast]
  have hderiv (i : I) : (F i).derivative = -Polynomial.C (x i) := by simp [F, Polynomial.derivative_mul]
  have hweight : (∑ i, ∏ j ∈ (univ : Finset I).erase i, F j) =
      Polynomial.C (d+1 : R) * Q - Polynomial.X * Q.derivative := by
    rw [← hconst, show Q.derivative = ∑ i, (∏ j ∈ (univ : Finset I).erase i, F j) * (F i).derivative from
      Polynomial.derivative_prod_finset, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [hderiv i, show Q = (∏ j ∈ (univ : Finset I).erase i, F j) * F i from
      (prod_erase_mul _ F (mem_univ i)).symm]
    unfold F
    ring
  rw [hA, Polynomial.coeff_coe, hQ, hweight, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  cases k with
  | zero => simp
  | succ k => rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Nat.cast_succ]; ring

private theorem charpolyRev_conjugate (U B V : Matrix I I R) (hu : U*V = 1) :
    (U*B*V).charpolyRev = B.charpolyRev := by
  apply Polynomial.coe_injective
  rw [← detSeries_eq_charpolyRev, ← detSeries_eq_charpolyRev, seriesMatrix_conjugate U B V hu]
  let E := (PowerSeries.C : R →+* PowerSeries R).mapMatrix (m := I)
  change (E U * seriesMatrix B * E V).det = (seriesMatrix B).det
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, ← map_mul, hu, map_one,
    Matrix.det_one, one_mul]

private theorem adjCoeff_hermitian (B : Matrix I I ℂ) (hB : B.IsHermitian) (k : ℕ) :
    PowerSeries.coeff k (adjSeries B) = ((d+1 : ℂ) - k) * B.charpolyRev.coeff k := by
  let U : Matrix I I ℂ := hB.eigenvectorUnitary
  let V : Matrix I I ℂ := star U
  let x : I → ℂ := RCLike.ofReal ∘ hB.eigenvalues
  have h : B = U * Matrix.diagonal x * V := by
    simpa only [U, V, x, Unitary.conjStarAlgAut_apply] using hB.spectral_theorem
  have hu : U*V = 1 := Unitary.coe_mul_star_self hB.eigenvectorUnitary
  have hv : V*U = 1 := Unitary.coe_star_mul_self hB.eigenvectorUnitary
  rw [h, adjSeries_conjugate U _ V hu hv, charpolyRev_conjugate U _ V hu]
  exact diagAdj_coeff x k

private theorem map_detSeries {S : Type*} [CommRing S] (f : R →+* S) (B : Matrix I I R) :
    PowerSeries.map f (seriesMatrix B).det = (seriesMatrix (B.map f)).det := by
  rw [RingHom.map_det, map_seriesMatrix]

private theorem adjCoeff_universal (n k : ℕ) :
    let B : Matrix (Fin (n+1)) (Fin (n+1)) (MvPolynomial (Fin (n+1) × Fin (n+1)) ℂ) :=
      Matrix.mvPolynomialX (Fin (n+1)) (Fin (n+1)) ℂ
    PowerSeries.coeff k (adjSeries B) =
      ((n+1 : MvPolynomial (Fin (n+1) × Fin (n+1)) ℂ) - k) * PowerSeries.coeff k (seriesMatrix B).det := by
  intro B
  apply polynomial_eq_of_eval_hermitian
  intro A hA
  let e : MvPolynomial (Fin (n+1) × Fin (n+1)) ℂ →+* ℂ := (MvPolynomial.aeval (fun ij => A ij.1 ij.2)).toRingHom
  have he : B.map e = A := Matrix.mvPolynomialX_mapMatrix_aeval ℂ A
  change e (PowerSeries.coeff k (adjSeries B)) = e ((_ - _) * PowerSeries.coeff k (seriesMatrix B).det)
  simp only [map_mul, map_sub, map_add, map_one, map_natCast, ← PowerSeries.coeff_map]
  rw [map_adjSeries, map_detSeries, he, detSeries_eq_charpolyRev, Polynomial.coeff_coe]
  exact adjCoeff_hermitian A hA k

theorem adjugate_trace_coeff [Algebra ℂ R] (B : Matrix I I R) (k : ℕ) :
    PowerSeries.coeff k (seriesMatrix B).adjugate.trace = ((d+1 : R) - k) * B.charpolyRev.coeff k := by
  let e : MvPolynomial (I × I) ℂ →+* R := (MvPolynomial.aeval (fun ij : I × I => B ij.1 ij.2)).toRingHom
  let A := Matrix.mvPolynomialX I I ℂ
  have h : A.map e = B := Matrix.mvPolynomialX_mapMatrix_aeval ℂ B
  have he := congrArg e (adjCoeff_universal d k)
  change e (PowerSeries.coeff k (adjSeries A)) = e ((_ - _) * PowerSeries.coeff k (seriesMatrix A).det) at he
  simp only [map_mul, map_sub, map_add, map_one, map_natCast, ← PowerSeries.coeff_map] at he
  rw [map_adjSeries, map_detSeries, h, detSeries_eq_charpolyRev, Polynomial.coeff_coe] at he
  exact he

def principalMinorSum (B : Matrix I I R) (j : ℕ) : R :=
  ∑ s ∈ (univ : Finset I).powersetCard j, (B.submatrix (Subtype.val : s → I) (Subtype.val : s → I)).det

theorem charpolyRev_coeff (B : Matrix I I R) (j : ℕ) :
    B.charpolyRev.coeff j = (-1)^j * principalMinorSum B j := by
  have h : B.charpolyRev = Matrix.det (1 + (Polynomial.X : Polynomial R) • (-B).map Polynomial.C) := by
    rw [Matrix.charpolyRev, sub_eq_add_neg, Matrix.map_neg Polynomial.C (map_neg Polynomial.C) B, smul_neg]
  rw [h, Matrix.coeff_det_one_add_X_smul_eq_sum_minors, principalMinorSum]
  simp only [Matrix.submatrix_neg, Pi.neg_apply, Matrix.det_neg, Fintype.card_coe, mul_sum]
  exact sum_congr rfl fun s hs => by rw [(mem_powersetCard.mp hs).2]

/-- The trace-power formula with the signed principal-minor weights of the manuscript. -/
theorem trace_power_minors [Algebra ℂ R] (B : Matrix I I R) (k : ℕ) :
    (B^k).trace = ∑ ij ∈ antidiagonal k,
      ((d+1 : R) - ij.1) * ((-1)^ij.1 * principalMinorSum B ij.1) * diagonalSum B ij.2 := by
  rw [trace_power_convolution]
  simp only [adjugate_trace_coeff, charpolyRev_coeff]

end TotalProduct.DirectionMoments

#print axioms TotalProduct.DirectionMoments.trace_generating_identity
#print axioms TotalProduct.DirectionMoments.trace_power_convolution
#print axioms TotalProduct.DirectionMoments.trace_power_minors
