module

public import Proof.DegreeTwo
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FinCases

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The trace coefficient for the four quaternion representatives of the Klein group. -/

noncomputable section
open MvPolynomial Finset

namespace TotalProduct.Klein

def uniformExponent (d t : ℕ) : Fin d →₀ ℕ := t • Polar.full (Fin d)

@[simp] theorem uniformExponent_apply (d t : ℕ) (i : Fin d) :
    uniformExponent d t i = t := by
  have h : Polar.full (Fin d) i = 1 := by
    simp [Polar.full, Finsupp.finsetSum_apply, Finsupp.single_apply]
  simp [uniformExponent, h]

abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℂ

def pure : Matrix (Fin 2) (Fin 2) (Poly 3) :=
  !![X 0 * C Complex.I, X 1 + X 2 * C Complex.I;
     -X 1 + X 2 * C Complex.I, -X 0 * C Complex.I]

private def squares : Poly 3 := ∑ i : Fin 3, X i ^ 2

private theorem trace_pure : pure.trace = 0 := by
  simp [pure, Matrix.trace_fin_two, neg_mul]

private theorem det_pure : pure.det = squares := by
  have hi : (C Complex.I : Poly 3)^2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
  rw [Matrix.det_fin_two]
  simp only [pure, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.of_apply,
    squares, Fin.sum_univ_three]
  linear_combination -(X (0 : Fin 3)^2 + X (2 : Fin 3)^2) * hi

private theorem pure_pow_even (k : ℕ) : pure^(2*k) = (-squares)^k • (1 : Matrix (Fin 2) (Fin 2) (Poly 3)) := by
  have h : pure^2 = (-squares) • (1 : Matrix (Fin 2) (Fin 2) (Poly 3)) := by
    rw [Polar.matrix_sq, trace_pure, det_pure, zero_smul, zero_sub, neg_smul]
  rw [pow_mul, h]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, smul_mul_smul_comm, mul_one, pow_succ]

private theorem trace_pure_even (k : ℕ) : (pure^(2*k)).trace = 2*(-squares)^k := by
  rw [pure_pow_even, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat]
  exact mul_comm _ _

def pencil : Matrix (Fin 2) (Fin 2) (Poly 4) :=
  (X (0 : Fin 4) : Poly 4) • (1 : Matrix (Fin 2) (Fin 2) (Poly 4)) +
    (rename (R := ℂ) Fin.succ).toRingHom.mapMatrix pure

private theorem coeff_scalar_split (t r : ℕ) (P : Poly 3) :
    (X (0 : Fin 4)^r * rename Fin.succ P).coeff (uniformExponent 4 t) =
      if r = t then P.coeff (uniformExponent 3 t) else 0 := by
  rw [X_pow_eq_monomial, coeff_monomial_mul']
  simp only [Finsupp.single_le_iff, uniformExponent_apply]
  by_cases he : r = t
  · subst r
    simp only [le_rfl, ite_eq_left, one_mul]
    have h : uniformExponent 4 t - Finsupp.single 0 t =
        (uniformExponent 3 t).mapDomain Fin.succ := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · have hn : (0 : Fin 4) ∉ Set.range (@Fin.succ 3) := by simp
        rw [Finsupp.mapDomain_of_notMem_range _ _ hn]
        simp
      · simp [Finsupp.mapDomain_apply_of_injective (Fin.succ_injective 3)]
    rw [h, coeff_rename_mapDomain _ (Fin.succ_injective 3)]
  · rw [ite_eq_right he]
    by_cases hr : r ≤ t
    · rw [ite_eq_left hr, one_mul]
      apply coeff_rename_eq_zero
      intro u hu
      have h0 := DFunLike.congr_fun hu (0 : Fin 4)
      rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)] at h0
      have hp : 0 < t-r := by omega
      simp at h0
      omega
    · rw [ite_eq_right hr]

private theorem squares_coeff (t : ℕ) :
    (squares^(3*t)).coeff (uniformExponent 3 (2*t)) = ((uniformExponent 3 t).multinomial : ℂ) := by
  have h : (2 : ℕ) • uniformExponent 3 t = uniformExponent 3 (2*t) := by ext; simp
  have he : (expand 2 (∑ i : Fin 3, X i : Poly 3)) = squares := by
    simp [squares, expand_X]
  rw [← he, ← map_pow, ← h, coeff_expand_smul 2 (by decide)]
  rw [coeff_sum_X_pow_of_fintype]
  have hs : (uniformExponent 3 t).sum (fun _ n => n) = 3*t := by
    rw [Finsupp.sum_of_support_subset _ (subset_univ _) _ (by simp)]
    simp
  rw [hs, ite_eq_left rfl]

private theorem trace_coeff_split (n q : ℕ) (hq : q ≤ n) :
    (pencil^n).trace.coeff (uniformExponent 4 q) =
      (n.choose q : ℂ) * (pure^(n-q)).trace.coeff (uniformExponent 3 q) := by
  let R := rename (R := ℂ) (@Fin.succ 3)
  let D := R.toRingHom.mapMatrix pure
  let A : Matrix (Fin 2) (Fin 2) (Poly 4) :=
    (X (0 : Fin 4) : Poly 4) • (1 : Matrix (Fin 2) (Fin 2) (Poly 4))
  have hcomm : Commute A D := by
    change ((X (0 : Fin 4) : Poly 4) • 1) * D = D * ((X (0 : Fin 4) : Poly 4) • 1)
    rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have htrace (r : ℕ) :
      (A^r * D^(n-r) * (n.choose r : ℕ)).trace =
        (n.choose r : Poly 4) * (X (0 : Fin 4)^r * R (pure^(n-r)).trace) := by
    have hA : A^r = ((X (0 : Fin 4) : Poly 4)^r) • 1 := by
      induction r with
      | zero => simp [A]
      | succ r ih => rw [pow_succ, ih, show A = _ from rfl, smul_mul_smul_comm, mul_one, pow_succ]
    have hD : (D^(n-r)).trace = R (pure^(n-r)).trace := by
      change ((R.toRingHom.mapMatrix pure) ^ _).trace = _
      rw [← map_pow]
      simp [Matrix.trace, Matrix.diag]
    rw [hA, smul_mul_assoc, one_mul, ← nsmul_eq_mul']
    have hnat (k : ℕ) (B : Matrix (Fin 2) (Fin 2) (Poly 4)) :
        (k • B).trace = k • B.trace := map_nsmul (Matrix.traceAddMonoidHom (Fin 2) (Poly 4)) k B
    rw [hnat, Matrix.trace_smul, hD]
    simp [smul_eq_mul, nsmul_eq_mul]
  have hterm (r : ℕ) :
      ((A^r * D^(n-r) * (n.choose r : ℕ)).trace).coeff (uniformExponent 4 q) =
        if r = q then (n.choose r : ℂ) * (pure^(n-r)).trace.coeff (uniformExponent 3 q) else 0 := by
    rw [htrace, ← map_natCast C, coeff_C_mul]
    change _ * (X (0 : Fin 4)^r * (rename Fin.succ) (pure^(n-r)).trace).coeff _ = _
    rw [coeff_scalar_split]
    split_ifs <;> simp
  change ((A+D)^n).trace.coeff _ = _
  rw [hcomm.add_pow, Matrix.trace_sum, coeff_sum]
  simp_rw [hterm]
  rw [sum_eq_single_of_mem q (mem_range.mpr (by omega))]
  · rw [ite_eq_left rfl]
  · intro i _ hi
    exact ite_eq_right hi

theorem trace_coeff (t : ℕ) :
    (pencil^(8*t)).trace.coeff (uniformExponent 4 (2*t)) =
      (2 : ℂ) * (-1)^(3*t) * ((8*t).choose (2*t) : ℂ) * (uniformExponent 3 t).multinomial := by
  rw [trace_coeff_split _ _ (by omega), show 8*t-2*t = 2*(3*t) by omega, trace_pure_even,
    ← map_ofNat C 2, coeff_C_mul, neg_pow,
    show (-1 : Poly 3) = C (-1 : ℂ) by rw [map_neg, map_one], ← map_pow, coeff_C_mul, squares_coeff]
  ring

theorem trace_coeff_odd (q : ℕ) (hq : Odd q) :
    (pencil^(4*q)).trace.coeff (uniformExponent 4 q) = 0 := by
  obtain ⟨t, ht⟩ := hq
  rw [trace_coeff_split _ _ (by omega), show 4*q-q = 2*(3*t+1)+1 by omega, pow_succ,
    pure_pow_even, smul_mul_assoc, one_mul, Matrix.trace_smul, trace_pure, smul_zero]
  simp

end TotalProduct.Klein

#print axioms TotalProduct.Klein.trace_coeff
#print axioms TotalProduct.Klein.trace_coeff_odd
