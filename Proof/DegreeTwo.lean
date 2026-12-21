module

public import Proof.Polar
public import Proof.Model
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Degree two without an integral

In a commutative coefficient ring, even a multivariate polynomial ring,
the degree two matrix trace is computed by finite phase-balanced
binomial sums. The pencil in Polar.lean is a special case.
-/

noncomputable section
namespace Polar
open Polynomial Finset

variable {R : Type*} [CommRing R]

/-- The degree r coefficient from the two rows of a binary linear substitution. -/
def diag2 (B : Matrix (Fin 2) (Fin 2) R) (r s : ℕ) : R :=
  ((C (B 0 0) * X + C (B 0 1)) ^ r * (C (B 1 0) * X + C (B 1 1)) ^ s).coeff r

/-- Trace of the corresponding substitution on homogeneous binary forms. -/
def H2 (B : Matrix (Fin 2) (Fin 2) R) (n : ℕ) : R :=
  ∑ p ∈ antidiagonal n, diag2 B p.1 p.2

lemma coeff_binomial (a b : R) (n k : ℕ) :
    ((C a * X + C b) ^ n).coeff k = a ^ k * b ^ (n-k) * n.choose k := by
  have h (j : ℕ) :
      ((C a * X)^j * (C b)^(n-j) * (↑(n.choose j) : R[X])).coeff k =
        if k = j then a ^ j * b ^ (n-j) * n.choose j else 0 := by
    have q : (C a * X)^j * (C b)^(n-j) * (↑(n.choose j) : R[X]) =
        C (a ^ j * b ^ (n-j) * n.choose j) * X^j := by
      rw [map_mul, map_mul, map_pow, map_pow, map_natCast, mul_pow]
      ring
    rw [q, coeff_C_mul_X_pow]
  rw [add_pow, finsetSum_coeff]
  simp_rw [h]
  rw [sum_ite_eq]
  split
  · rfl
  · rename_i h'
    rw [Nat.choose_eq_zero_of_lt (by simpa using h'), Nat.cast_zero, mul_zero]

variable (B : Matrix (Fin 2) (Fin 2) R)

/-- Balanced transitions in equal numbers in the two directions. -/
theorem diag2_binomial (r s : ℕ) : diag2 B r s =
    ∑ k ∈ range (r+1),
      (r.choose k : R) * (s.choose k : R) *
      (B 0 0)^(r-k) * (B 0 1)^k * (B 1 0)^k * (B 1 1)^(s-k) := by
  rw [diag2, mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ r := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [coeff_binomial, coeff_binomial]
  simp only [Nat.choose_symm hk', Nat.sub_sub_self hk']
  ring

lemma diag2_zero_left (s : ℕ) : diag2 B 0 s = (B 1 1)^s := by
  simp [diag2, coeff_zero_eq_eval_zero]

lemma diag2_zero_right (r : ℕ) : diag2 B r 0 = (B 0 0)^r := by
  simp [diag2, coeff_binomial]

lemma diag2_step (r s : ℕ) :
    diag2 B (r+1) (s+1) = B 0 0 * diag2 B r (s+1)
      + B 1 1 * diag2 B (r+1) s - B.det * diag2 B r s := by
  let f : R[X] := C (B 0 0) * X + C (B 0 1)
  let g : R[X] := C (B 1 0) * X + C (B 1 1)
  have hp : f^(r+1) * g^(s+1) =
      C (B 0 0) * (X * (f^r * g^(s+1))) + C (B 1 1) * (f^(r+1) * g^s)
        - C B.det * (X * (f^r * g^s)) := by
    rw [pow_succ, pow_succ, Matrix.det_fin_two, map_sub, map_mul, map_mul]
    dsimp [f, g]
    ring
  change (f^(r+1) * g^(s+1)).coeff (r+1) = _
  rw [hp, coeff_sub, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_X_mul, coeff_X_mul]
  rfl

lemma H2_zero : H2 B 0 = 1 := by simp [H2, diag2_zero_left]

lemma H2_one : H2 B 1 = B.trace := by
  rw [H2, show 1 = 0+1 from rfl, Finset.Nat.sum_antidiagonal_succ]
  simp [Matrix.trace_fin_two, diag2_zero_left, diag2_zero_right, add_comm]

theorem H2_step (n : ℕ) :
    H2 B (n+2) = B.trace * H2 B (n+1) - B.det * H2 B n := by
  have left : H2 B (n+1) = B 1 1 ^ (n+1) +
      ∑ p ∈ antidiagonal n, diag2 B (p.1+1) p.2 := by
    rw [H2, Finset.Nat.sum_antidiagonal_succ, diag2_zero_left]
  have right : H2 B (n+1) = B 0 0 ^ (n+1) +
      ∑ p ∈ antidiagonal n, diag2 B p.1 (p.2+1) := by
    rw [H2, Finset.Nat.sum_antidiagonal_succ', diag2_zero_right]
  rw [Matrix.trace_fin_two, add_mul, right]
  rw [show B 1 1 * (B 0 0 ^ (n+1) +
      ∑ p ∈ antidiagonal n, diag2 B p.1 (p.2+1)) = B 1 1 * (B 1 1 ^ (n+1) +
      ∑ p ∈ antidiagonal n, diag2 B (p.1+1) p.2) by rw [← right, left]]
  rw [H2, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ',
    diag2_zero_left, diag2_zero_right]
  simp only [diag2_step, sum_sub_distrib, sum_add_distrib, ← mul_sum, H2]
  ring

theorem matrix_sq :
    B ^ 2 = B.trace • B - B.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

theorem matrix_pow_succ (n : ℕ) :
    B ^ (n+1) = H2 B (n+1) • (1 : Matrix (Fin 2) (Fin 2) R)
      + H2 B n • (B - B.trace • (1 : Matrix (Fin 2) (Fin 2) R)) := by
  induction n with
  | zero => simp [H2_zero, H2_one]
  | succ n ih =>
    rw [pow_succ, ih, add_mul, smul_mul_assoc, smul_mul_assoc, sub_mul, smul_mul_assoc, one_mul,
      ← pow_two, matrix_sq, sub_right_comm, sub_self, zero_sub, smul_neg, H2_step, sub_smul,
      smul_sub, smul_smul, smul_smul, mul_comm (H2 B n), mul_comm (H2 B (n+1))]
    abel

theorem trace_pow_succ (n : ℕ) :
    (B ^ (n+1)).trace = 2 * H2 B (n+1) - B.trace * H2 B n := by
  rw [matrix_pow_succ, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  simp only [smul_eq_mul, Nat.cast_ofNat]
  ring


/-- A finite sum with no polynomial coefficients in an auxiliary univariate variable.
It includes each diagonal choice r,s and all balanced off-diagonal exponents k. -/
def balanced2 (B : Matrix (Fin 2) (Fin 2) R) (n : ℕ) : R :=
  ∑ p ∈ antidiagonal n, ∑ k ∈ range (p.1+1),
    (p.1.choose k : R) * (p.2.choose k : R) *
    (B 0 0)^(p.1-k) * (B 0 1)^k * (B 1 0)^k * (B 1 1)^(p.2-k)

theorem H2_eq_balanced2 (n : ℕ) : H2 B n = balanced2 B n := by
  simp only [balanced2, H2, diag2_binomial]

/-- Exact algebraic counterpart of the degree-two trace formula for positive n. -/
theorem trace_pow_balanced2 {n : ℕ} (hn : 0 < n) :
    (B ^ n).trace = 2 * balanced2 B n - B.trace * balanced2 B (n-1) := by
  cases n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ n => rw [trace_pow_succ, H2_eq_balanced2, H2_eq_balanced2]; rfl

open TotalProduct

theorem sum_trace_rep_two {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (ρ : G →* Matrix (Fin 2) (Fin 2) R) :
    (∑ e : Ordering G, Matrix.trace (ρ (outcome e))) =
    (2 * balanced2 (pencil ρ) (Fintype.card G) -
      (pencil ρ).trace * balanced2 (pencil ρ) (Fintype.card G - 1)).coeff (full G) := by
  unfold outcome
  rw [← coeff_trace_rep, trace_pow_balanced2 _ Fintype.card_pos]

end Polar
#print axioms Polar.trace_pow_succ
#print axioms Polar.diag2_binomial
#print axioms Polar.sum_trace_rep_two

