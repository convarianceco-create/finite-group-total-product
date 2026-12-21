module

public import Proof.Polar
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Three-dimensional homogeneous trace reduction

We realize the diagonal terms of a homogeneous substitution by coefficient
extraction. A determinant cancellation gives the recurrence, including every
face of the exponent simplex. The coefficient ring can itself be a polynomial
ring with the twelve letter variables.
-/

noncomputable section
namespace Polar.Three
open Finset MvPolynomial
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
variable {R : Type*} [CommRing R]
local notation "M" => Matrix (Fin 3) (Fin 3) R
local notation "P" => MvPolynomial (Fin 3) R

def idx (r s t : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 r + Finsupp.single 1 s + Finsupp.single 2 t

def row (B : M) (i : Fin 3) : P :=
  C (B i 0) * X 0 + C (B i 1) * X 1 + C (B i 2) * X 2

def minor (B : M) (i j : Fin 3) : R :=
  B i i * B j j - B i j * B j i

def sec (B : M) : R := minor B 0 1 + minor B 0 2 + minor B 1 2

def D (B : M) (r s t : ℕ) : R :=
  ((row B 0)^r * (row B 1)^s * (row B 2)^t).coeff (idx r s t)

abbrev Seq3 (R : Type*) := ℕ → ℕ → ℕ → R

def dx (F : Seq3 R) : Seq3 R
  | 0, _, _ => 0
  | r+1, s, t => F r s t

def dy (F : Seq3 R) : Seq3 R
  | _, 0, _ => 0
  | r, s+1, t => F r s t

def dz (F : Seq3 R) : Seq3 R
  | _, _, 0 => 0
  | r, s, t+1 => F r s t

lemma cf0 (r s t : ℕ) (p : P) :
    (X 0 * p).coeff (idx (r+1) s t) = p.coeff (idx r s t) := by
  have ha : idx (r+1) s t = Finsupp.single 0 1 + idx r s t := by
    unfold idx
    rw [Finsupp.single_add]
    abel
  rw [ha, coeff_X_mul]

lemma cf0z (s t : ℕ) (p : P) :
    (X 0 * p).coeff (idx 0 s t) = 0 := by
  rw [coeff_X_mul']
  simp [Finsupp.mem_support_iff, idx]

lemma cf1 (r s t : ℕ) (p : P) :
    (X 1 * p).coeff (idx r (s+1) t) = p.coeff (idx r s t) := by
  have ha : idx r (s+1) t = Finsupp.single 1 1 + idx r s t := by
    unfold idx
    rw [Finsupp.single_add]
    abel
  rw [ha, coeff_X_mul]

lemma cf1z (r t : ℕ) (p : P) :
    (X 1 * p).coeff (idx r 0 t) = 0 := by
  rw [coeff_X_mul']
  simp [Finsupp.mem_support_iff, idx]

lemma cf2 (r s t : ℕ) (p : P) :
    (X 2 * p).coeff (idx r s (t+1)) = p.coeff (idx r s t) := by
  have ha : idx r s (t+1) = Finsupp.single 2 1 + idx r s t := by
    unfold idx
    rw [Finsupp.single_add]
    abel
  rw [ha, coeff_X_mul]

lemma cf2z (r s : ℕ) (p : P) :
    (X 2 * p).coeff (idx r s 0) = 0 := by
  rw [coeff_X_mul']
  simp [Finsupp.mem_support_iff, idx]

set_option linter.unusedSimpArgs false in
/-- The full three-row determinant identity with shifts into negative
exponents defined to be zero. -/
theorem diagonal_step (B : M) (r s t : ℕ) (h : 0 < r+s+t) :
    D B r s t =
    B 0 0 * dx (D B) r s t + B 1 1 * dy (D B) r s t + B 2 2 * dz (D B) r s t
    - minor B 0 1 * dx (dy (D B)) r s t - minor B 0 2 * dx (dz (D B)) r s t
    - minor B 1 2 * dy (dz (D B)) r s t + B.det * dx (dy (dz (D B))) r s t := by
  rcases r with _ | r <;> rcases s with _ | s <;> rcases t with _ | t
  · exact (Nat.lt_irrefl _ h).elim
  · have hp : (row B 0)^0 * (row B 1)^0 * (row B 2)^(t+1) =
        C (B 2 2) * (X 2 * ((row B 0)^0 * (row B 1)^0 * (row B 2)^t))
         + X 0 * (C (B 2 0) * (row B 2)^t)
         + X 1 * (C (B 2 1) * (row B 2)^t) := by
      simp only [pow_succ, pow_zero, minor, map_sub, map_mul, map_add, row]
      ring
    have hh := congrArg (fun p : P => p.coeff (idx 0 0 (t+1))) hp
    simp only [dx, dy, dz, D, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply, Finsupp.sub_apply, coeff_C_mul, cf0, cf1, cf2, cf0z, cf1z, cf2z, add_zero, zero_add, mul_zero, sub_zero] at hh ⊢
    exact hh
  · have hp : (row B 0)^0 * (row B 1)^(s+1) * (row B 2)^0 =
        C (B 1 1) * (X 1 * ((row B 0)^0 * (row B 1)^s * (row B 2)^0))
         + X 0 * (C (B 1 0) * (row B 1)^s)
         + X 2 * (C (B 1 2) * (row B 1)^s) := by
      simp only [pow_succ, pow_zero, minor, map_sub, map_mul, map_add, row]
      ring
    have hh := congrArg (fun p : P => p.coeff (idx 0 (s+1) 0)) hp
    simp only [dx, dy, dz, D, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply, Finsupp.sub_apply, coeff_C_mul, cf0, cf1, cf2, cf0z, cf1z, cf2z, add_zero, zero_add, mul_zero, sub_zero] at hh ⊢
    exact hh
  · have hp : (row B 0)^0 * (row B 1)^(s+1) * (row B 2)^(t+1) =
        C (B 1 1) * (X 1 * ((row B 0)^0 * (row B 1)^s * (row B 2)^(t+1)))
         + C (B 2 2) * (X 2 * ((row B 0)^0 * (row B 1)^(s+1) * (row B 2)^t))
         - C (minor B 1 2) * (X 1 * (X 2 * ((row B 0)^0 * (row B 1)^s * (row B 2)^t)))
         + X 0 * ((C (B 1 0) * C (B 2 1) * X 1 + C (B 1 2) * C (B 2 0) * X 2 + C (B 1 0) * C (B 2 0) * X 0) * (row B 1)^s * (row B 2)^t) := by
      simp only [pow_succ, pow_zero, minor, map_sub, map_mul, map_add, row]
      ring
    have hh := congrArg (fun p : P => p.coeff (idx 0 (s+1) (t+1))) hp
    simp only [dx, dy, dz, D, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply, Finsupp.sub_apply, coeff_C_mul, cf0, cf1, cf2, cf0z, cf1z, cf2z, add_zero, zero_add, mul_zero, sub_zero] at hh ⊢
    exact hh
  · have hp : (row B 0)^(r+1) * (row B 1)^0 * (row B 2)^0 =
        C (B 0 0) * (X 0 * ((row B 0)^r * (row B 1)^0 * (row B 2)^0))
         + X 1 * (C (B 0 1) * (row B 0)^r)
         + X 2 * (C (B 0 2) * (row B 0)^r) := by
      simp only [pow_succ, pow_zero, minor, map_sub, map_mul, map_add, row]
      ring
    have hh := congrArg (fun p : P => p.coeff (idx (r+1) 0 0)) hp
    simp only [dx, dy, dz, D, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply, Finsupp.sub_apply, coeff_C_mul, cf0, cf1, cf2, cf0z, cf1z, cf2z, add_zero, zero_add, mul_zero, sub_zero] at hh ⊢
    exact hh
  · have hp : (row B 0)^(r+1) * (row B 1)^0 * (row B 2)^(t+1) =
        C (B 0 0) * (X 0 * ((row B 0)^r * (row B 1)^0 * (row B 2)^(t+1)))
         + C (B 2 2) * (X 2 * ((row B 0)^(r+1) * (row B 1)^0 * (row B 2)^t))
         - C (minor B 0 2) * (X 0 * (X 2 * ((row B 0)^r * (row B 1)^0 * (row B 2)^t)))
         + X 1 * ((C (B 0 1) * C (B 2 0) * X 0 + C (B 0 2) * C (B 2 1) * X 2 + C (B 0 1) * C (B 2 1) * X 1) * (row B 0)^r * (row B 2)^t) := by
      simp only [pow_succ, pow_zero, minor, map_sub, map_mul, map_add, row]
      ring
    have hh := congrArg (fun p : P => p.coeff (idx (r+1) 0 (t+1))) hp
    simp only [dx, dy, dz, D, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply, Finsupp.sub_apply, coeff_C_mul, cf0, cf1, cf2, cf0z, cf1z, cf2z, add_zero, zero_add, mul_zero, sub_zero] at hh ⊢
    exact hh
  · have hp : (row B 0)^(r+1) * (row B 1)^(s+1) * (row B 2)^0 =
        C (B 0 0) * (X 0 * ((row B 0)^r * (row B 1)^(s+1) * (row B 2)^0))
         + C (B 1 1) * (X 1 * ((row B 0)^(r+1) * (row B 1)^s * (row B 2)^0))
         - C (minor B 0 1) * (X 0 * (X 1 * ((row B 0)^r * (row B 1)^s * (row B 2)^0)))
         + X 2 * ((C (B 0 2) * C (B 1 0) * X 0 + C (B 0 1) * C (B 1 2) * X 1 + C (B 0 2) * C (B 1 2) * X 2) * (row B 0)^r * (row B 1)^s) := by
      simp only [pow_succ, pow_zero, minor, map_sub, map_mul, map_add, row]
      ring
    have hh := congrArg (fun p : P => p.coeff (idx (r+1) (s+1) 0)) hp
    simp only [dx, dy, dz, D, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply, Finsupp.sub_apply, coeff_C_mul, cf0, cf1, cf2, cf0z, cf1z, cf2z, add_zero, zero_add, mul_zero, sub_zero] at hh ⊢
    exact hh
  · have hp : (row B 0)^(r+1) * (row B 1)^(s+1) * (row B 2)^(t+1) =
        C (B 0 0) * (X 0 * ((row B 0)^r * (row B 1)^(s+1) * (row B 2)^(t+1)))
         + C (B 1 1) * (X 1 * ((row B 0)^(r+1) * (row B 1)^s * (row B 2)^(t+1)))
         + C (B 2 2) * (X 2 * ((row B 0)^(r+1) * (row B 1)^(s+1) * (row B 2)^t))
         - C (minor B 0 1) * (X 0 * (X 1 * ((row B 0)^r * (row B 1)^s * (row B 2)^(t+1))))
         - C (minor B 0 2) * (X 0 * (X 2 * ((row B 0)^r * (row B 1)^(s+1) * (row B 2)^t)))
         - C (minor B 1 2) * (X 1 * (X 2 * ((row B 0)^(r+1) * (row B 1)^s * (row B 2)^t)))
         + C B.det * (X 0 * (X 1 * (X 2 * ((row B 0)^r * (row B 1)^s * (row B 2)^t)))) := by
      simp only [pow_succ, pow_zero, minor, Matrix.det_fin_three, map_sub, map_mul, map_add, row]
      ring
    have hh := congrArg (fun p : P => p.coeff (idx (r+1) (s+1) (t+1))) hp
    simp only [dx, dy, dz, D, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply, Finsupp.sub_apply, coeff_C_mul, cf0, cf1, cf2, cf0z, cf1z, cf2z, add_zero, zero_add, mul_zero, sub_zero] at hh ⊢
    exact hh

/-- Sum over all triples of fixed total. -/
def diagSum (n : ℕ) (F : Seq3 R) : R :=
  ∑ a ∈ antidiagonal n, ∑ b ∈ antidiagonal a.2, F a.1 b.1 b.2

theorem sum_dx (n : ℕ) (F : Seq3 R) :
    diagSum (n+1) (dx F) = diagSum n F := by
  rw [diagSum, Finset.Nat.sum_antidiagonal_succ]
  simp only [dx, sum_const_zero, zero_add, diagSum]

theorem sum_dy (n : ℕ) (F : Seq3 R) :
    diagSum (n+1) (dy F) = diagSum n F := by
  rw [diagSum, Finset.Nat.sum_antidiagonal_succ']
  simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, sum_singleton,
    dy, zero_add, diagSum]

theorem sum_dz (n : ℕ) (F : Seq3 R) :
    diagSum (n+1) (dz F) = diagSum n F := by
  rw [diagSum, Finset.Nat.sum_antidiagonal_succ']
  simp only [Finset.Nat.sum_antidiagonal_succ', Finset.Nat.antidiagonal_zero, sum_singleton,
    dz, zero_add, diagSum]

def H (B : M) (n : ℕ) : R := diagSum n (D B)

theorem sum_zero (F : Seq3 R) : diagSum 0 F = F 0 0 0 := by
  simp [diagSum]

lemma refold (B : M) (n : ℕ) : diagSum n (D B) = H B n := rfl

theorem H_zero (B : M) : H B 0 = 1 := by
  rw [H, sum_zero]
  simp [D, idx]

theorem sum_diag_step (B : M) (n : ℕ) :
    H B (n+1) =
      B 0 0 * diagSum (n+1) (dx (D B)) +
      B 1 1 * diagSum (n+1) (dy (D B)) +
      B 2 2 * diagSum (n+1) (dz (D B)) -
      minor B 0 1 * diagSum (n+1) (dx (dy (D B))) -
      minor B 0 2 * diagSum (n+1) (dx (dz (D B))) -
      minor B 1 2 * diagSum (n+1) (dy (dz (D B))) +
      B.det * diagSum (n+1) (dx (dy (dz (D B)))) := by
  simp only [H, diagSum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => diagonal_step B _ _ _ ?_
  have h₁ := mem_antidiagonal.mp ha
  have h₂ := mem_antidiagonal.mp hb
  omega

theorem H_one (B : M) : H B 1 = B.trace := by
  have h := sum_diag_step B 0
  simp only [sum_dx, sum_dy, sum_dz, refold, H_zero] at h
  simp only [sum_zero, dy, dz,
    mul_zero, sub_zero, add_zero, mul_one] at h
  simpa [Matrix.trace, Fin.sum_univ_three] using h

theorem H_two (B : M) : H B 2 = B.trace ^ 2 - sec B := by
  have h := sum_diag_step B 1
  simp only [sum_dx, sum_dy, sum_dz, refold, H_one, H_zero] at h
  simp only [sum_zero, dz, mul_one,
    mul_zero, add_zero] at h
  rw [h]
  simp only [Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply, sec]
  ring

theorem H_step (B : M) (n : ℕ) :
    H B (n+3) = B.trace * H B (n+2) - sec B * H B (n+1) + B.det * H B n := by
  have h := sum_diag_step B (n+2)
  simp only [sum_dx, sum_dy, sum_dz, refold] at h
  rw [h]
  simp only [Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply, sec]
  ring

theorem trace_sq (B : M) :
    (B^2).trace = B.trace^2 - 2 * sec B := by
  simp only [pow_two, Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply,
    Matrix.mul_apply, sec, minor]
  ring

theorem ch (B : M) :
    B^3 = B.trace • B^2 - sec B • B + B.det • (1 : M) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply,
      Matrix.det_fin_three, sec, minor] <;> ring

theorem matrix_pow (B : M) (n : ℕ) :
    B^(n+2) = H B n • B^2 + (H B (n+1) - B.trace * H B n) • B +
      (H B (n+2) - B.trace * H B (n+1) + sec B * H B n) • (1 : M) := by
  induction n with
  | zero =>
    simp [H_zero, H_one, H_two, pow_two]
  | succ n ih =>
    rw [show n.succ + 2 = n+2+1 from rfl, pow_succ, ih]
    rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      ← pow_succ, ← pow_two, one_mul, ch, H_step]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring

/-- Dimension-three instance of the elementary / complete homogeneous trace identity.
The factors 3, −2, 1 are the three weights in the differential certificate. -/
theorem trace_pow (B : M) (n : ℕ) :
    (B^(n+2)).trace = 3 * H B (n+2) - 2 * B.trace * H B (n+1) + sec B * H B n := by
  rw [matrix_pow, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_smul, trace_sq, Matrix.trace_one, Fintype.card_fin]
  simp only [smul_eq_mul, Nat.cast_ofNat]
  ring

end Polar.Three
#print axioms Polar.Three.trace_pow
