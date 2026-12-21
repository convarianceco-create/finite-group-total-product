module

public import Proof.Polar
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Transposing a linear substitution in a multivariate coefficient

All arguments work over a commutative ring. The factorial pairing avoids
division and moves the large labelled exponent from the matrix variables
to a product of powers of the transposed letter forms.
-/

noncomputable section
namespace Polar
open MvPolynomial
variable {I J R : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [CommRing R]

def fact (m : I →₀ ℕ) : R := ∏ i, ((m i).factorial : R)

def pair (p q : MvPolynomial I R) : R :=
  ∑ m ∈ q.support, fact m * p.coeff m * q.coeff m

def substLin (A : I → J → R) : MvPolynomial I R →ₐ[R] MvPolynomial J R :=
  aeval (fun i => ∑ j, C (A i j) * X j)

theorem fact_step (m : I →₀ ℕ) (i : I) :
    fact (R:=R) (m + Finsupp.single i 1) = (m i + 1 : R) * fact m := by
  have h : ∏ j ∈ Finset.univ.erase i, (((m + Finsupp.single i 1 : I →₀ ℕ) j).factorial : R) =
      ∏ j ∈ Finset.univ.erase i, ((m j).factorial : R) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [(Finset.mem_erase.mp hj).1.symm]
  unfold fact
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), h]
  conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp [Nat.factorial_succ, mul_assoc]

omit [DecidableEq I] in
theorem pair_monomial (p : MvPolynomial I R) (m : I →₀ ℕ) (a : R) :
    pair p (monomial m a) = fact m * p.coeff m * a := by
  change (monomial m a).coeff.sum (fun j b => fact j * p.coeff j * b) = _
  exact sum_monomial_eq (by simp)

omit [DecidableEq I] in
theorem pair_sum_of_subset (p q : MvPolynomial I R) (s : Finset (I →₀ ℕ)) (hs : q.support ⊆ s) :
    pair p q = ∑ m ∈ s, fact m * p.coeff m * q.coeff m := by
  refine Finset.sum_subset hs ?_
  intro m _ hm
  rw [notMem_support_iff.mp hm, mul_zero]

theorem pair_comm (p q : MvPolynomial I R) : pair p q = pair q p := by
  rw [pair_sum_of_subset p q (p.support ∪ q.support) Finset.subset_union_right,
      pair_sum_of_subset q p (p.support ∪ q.support) Finset.subset_union_left]
  exact Finset.sum_congr rfl fun m _ => mul_right_comm _ _ _

omit [DecidableEq I] in
theorem pair_add (p q w : MvPolynomial I R) :
    pair (p + q) w = pair p w + pair q w := by
  simp [pair, mul_add, add_mul, Finset.sum_add_distrib]

omit [DecidableEq I] in
theorem pair_cmul (c : R) (p q : MvPolynomial I R) :
    pair (C c * p) q = c * pair p q := by
  rw [pair, pair, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_C_mul]
  ring

omit [DecidableEq I] in
theorem pair_sum {K : Type*} (s : Finset K) (p : K → MvPolynomial I R) (q : MvPolynomial I R) :
    pair (∑ k ∈ s, p k) q = ∑ k ∈ s, pair (p k) q := by
  simp only [pair, MvPolynomial.coeff_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem pair_deriv (i : I) (p q : MvPolynomial I R) :
    pair (pderiv i p) q = pair p (q * X i) := by
  induction q using MvPolynomial.induction_on' with
  | add q w hq hw =>
    rw [add_mul, pair_comm _ (q+w), pair_add, pair_comm _ (_+_), pair_add,
      pair_comm q, pair_comm w, hq, hw, pair_comm p, pair_comm p]
  | monomial m c =>
    rw [pair_monomial, X, monomial_mul_monomial, pair_monomial, coeff_pderiv, fact_step]
    ring

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem substLin_C (A : I → J → R) (a : R) : substLin A (C a) = C a := by
  rw [substLin, aeval_C]
  rfl

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem substLin_X (A : I → J → R) (i : I) :
    substLin A (X i) = ∑ j, C (A i j) * X j := aeval_X _ _

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem substLin_zero (A : I → J → R) (p : MvPolynomial I R) :
    (substLin A p).coeff 0 = p.coeff 0 := by
  change constantCoeff (substLin A p) = constantCoeff p
  induction p using MvPolynomial.induction_on with
  | C a => rw [substLin_C]; simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i _ => simp [substLin_X]

theorem pderiv_substLin (A : I → J → R) (p : MvPolynomial I R) (j : J) :
    pderiv j (substLin A p) =
      ∑ i, C (A i j) * substLin A (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k h =>
    rw [map_mul, pderiv_mul, h]
    simp only [pderiv_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib,
      Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    · simp [substLin_X, pderiv_X, Pi.single_apply, apply_ite, mul_comm]

theorem pair_substLin (A : I → J → R) (p : MvPolynomial I R) (q : MvPolynomial J R) :
    pair (substLin A p) q = pair p (substLin (fun j i => A i j) q) := by
  induction q using MvPolynomial.induction_on generalizing p with
  | C a =>
    rw [substLin_C]
    change pair _ (monomial 0 a) = pair p (monomial 0 a)
    rw [pair_monomial, pair_monomial, substLin_zero]
    simp [fact]
  | add q w hq hw =>
    rw [map_add, pair_comm, pair_add, pair_comm q, pair_comm w, hq, hw,
      pair_comm p (_+_), pair_add, pair_comm p, pair_comm p]
  | mul_X q j ih =>
    rw [← pair_deriv, pderiv_substLin, pair_sum, map_mul, substLin_X,
      Finset.mul_sum, pair_comm p, pair_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pair_cmul, ih, pair_deriv, pair_comm p, mul_left_comm (substLin _ q),
      pair_cmul]

theorem coeff_substLin (A : I → J → R) (p : MvPolynomial I R) (b : J →₀ ℕ) :
    fact b * (substLin A p).coeff b =
    pair p (∏ j, (∑ i, C (A i j) * X i) ^ (b j)) := by
  have h := pair_substLin A p (monomial b 1)
  rw [pair_monomial, mul_one, monomial_eq, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod] at h
  simpa only [map_pow, substLin_X] using h


/-- The square matrix of independent entry variables. -/
def entryVars (I R : Type*) [CommRing R] :
    Matrix I I (MvPolynomial (I × I) R) :=
  Matrix.of (fun i j => X (i,j))

/-- A single letter as a form in the matrix-entry variables. -/
def letterForm (B : Matrix I I R) : MvPolynomial (I × I) R :=
  ∑ k : I × I, C (B k.1 k.2) * X k

omit [DecidableEq J] in
theorem subst_matrix (A : J → Matrix I I R) :
    (substLin (fun (k : I × I) j => A j k.1 k.2)).toRingHom.mapMatrix (entryVars I R)
    = pencil A := by
  apply Matrix.ext
  intro i j
  rw [pencil, Matrix.sum_apply]
  change substLin (fun (k : I × I) j => A j k.1 k.2) (X (i,j)) = _
  rw [substLin_X]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Matrix.smul_apply, mul_comm]

theorem trace_pair (A : J → Matrix I I R) (b : J →₀ ℕ) (n : ℕ) :
    fact b * (Matrix.trace (pencil A ^ n)).coeff b =
      pair (Matrix.trace ((entryVars I R)^n)) (∏ j, (letterForm (A j)) ^ (b j)) := by
  let U := fun (k : I × I) j => A j k.1 k.2
  have h (B : Matrix I I (MvPolynomial (I × I) R)) :
      Matrix.trace ((substLin U).toRingHom.mapMatrix B) = substLin U (Matrix.trace B) := by
    simp [Matrix.trace, Matrix.diag, map_sum]
  rw [← subst_matrix, ← map_pow, h]
  exact coeff_substLin U _ _

end Polar
#print axioms Polar.coeff_substLin
#print axioms Polar.trace_pair

