module

public import Proof.ThreeRecurrence
public import Proof.WGThreeAverage
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The positive average represents complete homogeneous coefficients in
dimension three. The matrix entries may themselves be polynomials. -/

noncomputable section
open Finset MvPolynomial
open scoped ComplexConjugate

namespace TotalProduct.ThreeAverage

open Polar.Three

variable {R : Type*} [CommRing R] [Algebra ℂ R]

def evalCols (u : Fin 3 → ℂ) : MvPolynomial (Fin 3) R →+* R :=
  eval₂Hom (RingHom.id R) (fun i => algebraMap ℂ R (u i))

/-- The quadratic form of a matrix, in ordinary complex coordinates. -/
def quadratic (B : Matrix (Fin 3) (Fin 3) R) (u : Fin 3 → ℂ) : R :=
  ∑ i, conj (u i) • evalCols u (row B i)

theorem quadratic_eq (B : Matrix (Fin 3) (Fin 3) R) (u : Fin 3 → ℂ) :
    quadratic B u = ∑ i, ∑ j, (conj (u i) * u j) • B i j := by
  simp only [quadratic, row, evalCols, eval₂Hom_C, eval₂Hom_X', map_add, map_mul, RingHom.id_apply,
    Fin.sum_univ_three, Algebra.smul_def]
  ring

private def exponents (r s t : ℕ) : Fin 3 → ℕ := ![r, s, t]

private theorem idx_apply (r s t : ℕ) (i : Fin 3) : idx r s t i = exponents r s t i := by
  fin_cases i <;> simp [idx, exponents]

private theorem eval_scaled_expansion (φ : R →ₗ[ℂ] ℂ) (P : MvPolynomial (Fin 3) R)
    (a : Fin 3 → ℕ) (u : Fin 3 → ℂ) : φ ((∏ i, conj (u i)^a i) • evalCols u P) =
      ∑ d ∈ P.support, φ (P.coeff d) * ∏ i, conj (u i)^a i * u i^d i := by
  conv_lhs => rw [P.as_sum]
  simp only [map_sum, smul_sum]
  apply sum_congr rfl
  intro d _
  rw [evalCols, eval₂Hom_monomial, RingHom.id_apply, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [← map_pow, ← map_prod]
  rw [mul_comm (P.coeff d), ← Algebra.smul_def, ← mul_smul, LinearMap.map_smul, smul_eq_mul]
  simp only [map_prod, map_pow]
  rw [← prod_mul_distrib, mul_comm]

private theorem continuous_scaled_eval (φ : R →ₗ[ℂ] ℂ) (P : MvPolynomial (Fin 3) R)
    (a : Fin 3 → ℕ) : Continuous fun u : Fin 3 → ℂ => φ ((∏ i, conj (u i)^a i) • evalCols u P) := by
  simp_rw [eval_scaled_expansion]
  exact continuous_finsetSum _ fun d _ => (continuous_finsetProd _ fun i _ =>
    ((Complex.continuous_conj.comp (continuous_apply i)).pow _).mul ((continuous_apply i).pow _)).const_mul _

private theorem coeff_row_average {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (φ : R →ₗ[ℂ] ℂ) (P : MvPolynomial (Fin 3) R) (r s t : ℕ)
    (hN : r + s + t < N) (hP : P.IsHomogeneous (r + s + t)) :
    avg N ζ (fun u => φ ((∏ i, (conj (u i)) ^ exponents r s t i) • evalCols u P)) =
      (2 * (r.factorial : ℂ) * s.factorial * t.factorial / (r + s + t + 2).factorial) *
        φ (P.coeff (idx r s t)) := by
  let a := exponents r s t
  have ha (i : Fin 3) : a i < N := by fin_cases i <;> simp [a, exponents] <;> omega
  conv_lhs => arg 3; ext u; rw [eval_scaled_expansion]
  rw [avg_sum]
  · simp_rw [avg_const_mul]
    have hterm (d : Fin 3 →₀ ℕ) (hd : d ∈ P.support) :
        avg N ζ (fun u => ∏ i, conj (u i)^a i * u i^d i) =
          if d = idx r s t then 2 * (r.factorial : ℂ) * s.factorial * t.factorial /
            (r + s + t + 2).factorial else 0 := by
      rw [avg_monomial hζ a (fun i => d i) ha]
      · have hh : a = (fun i => d i) ↔ d = idx r s t := by
          constructor
          · intro h; ext i; exact (congrFun h i).symm.trans (idx_apply r s t i).symm
          · rintro rfl; exact funext (fun i => (idx_apply r s t i).symm)
        by_cases e : d = idx r s t
        · rw [ite_eq_left (hh.mpr e), ite_eq_left e]
          simp [Fin.prod_univ_three, Fin.sum_univ_three, a, exponents, mul_assoc]
        · rw [ite_eq_right (mt hh.mp e), ite_eq_right e]
      · intro i
        have hi : d i ≤ ∑ j : Fin 3, d j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
        rw [← Finsupp.sum_fintype d (fun _ m => m) (fun _ => rfl)] at hi
        change d i ≤ ∑ j ∈ d.support, d j at hi
        rw [← hP.degree_eq_sum_deg_support hd] at hi
        exact hi.trans_lt hN
    rw [sum_congr rfl (fun d hd => congrArg (fun x : ℂ => φ (P.coeff d) * x) (hterm d hd))]
    rw [sum_eq_single (idx r s t)]
    · simp [mul_comm]
    · intro d _ hd; simp [hd]
    · intro hd; rw [notMem_support_iff.mp hd, map_zero, zero_mul]
  · intro d _
    apply Continuous.const_mul
    exact continuous_finsetProd _ fun i _ =>
      ((Complex.continuous_conj.comp (continuous_apply i)).pow _).mul ((continuous_apply i).pow _)

omit [Algebra ℂ R] in
private theorem row_homogeneous (B : Matrix (Fin 3) (Fin 3) R) (i : Fin 3) :
    (row B i).IsHomogeneous 1 :=
  ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add (isHomogeneous_C_mul_X _ _)

private theorem choose_factor (r s t : ℕ) :
    ((r + s + t + 2).choose 2 : ℂ) * ((r + (s+t)).choose r : ℂ) * ((s+t).choose s : ℂ) *
      (2 * (r.factorial : ℂ) * s.factorial * t.factorial / (r + s + t + 2).factorial) = 1 := by
  have h₁ : ((r + (s+t)).choose r : ℂ) * r.factorial * (s+t).factorial = (r+(s+t)).factorial := by
    have h := Nat.add_choose_mul_factorial_mul_factorial (s+t) r
    rw [Nat.add_comm (s+t) r, Nat.mul_right_comm] at h
    exact_mod_cast h
  have h₂ : ((s+t).choose s : ℂ) * s.factorial * t.factorial = (s+t).factorial := by
    have h := Nat.add_choose_mul_factorial_mul_factorial t s
    rw [Nat.add_comm t s, Nat.mul_right_comm] at h
    exact_mod_cast h
  have h₃ : ((r+s+t+2).choose 2 : ℂ) * 2 * (r+s+t).factorial = (r+s+t+2).factorial := by
    have h := Nat.add_choose_mul_factorial_mul_factorial (r+s+t) 2
    rw [Nat.mul_right_comm, Nat.factorial_two] at h
    exact_mod_cast h
  rw [← mul_div_assoc, div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  rw [show ((r + s + t + 2).choose 2 : ℂ) * ((r + (s+t)).choose r : ℂ) * ((s+t).choose s : ℂ) *
      (2 * (r.factorial : ℂ) * s.factorial * t.factorial) =
        ((r+s+t+2).choose 2 : ℂ) * 2 * (((r+(s+t)).choose r : ℂ) * r.factorial *
          (((s+t).choose s : ℂ) * s.factorial * t.factorial)) by ring, h₂, h₁, ← Nat.add_assoc, h₃, one_mul]

private def triple (B : Matrix (Fin 3) (Fin 3) R) (φ : R →ₗ[ℂ] ℂ)
    (r s t : ℕ) (u : Fin 3 → ℂ) : ℂ :=
  φ ((∏ i, conj (u i)^exponents r s t i) • evalCols u ((row B 0)^r * (row B 1)^s * (row B 2)^t))

private theorem quadratic_pow_expansion (B : Matrix (Fin 3) (Fin 3) R) (φ : R →ₗ[ℂ] ℂ)
    (k : ℕ) (u : Fin 3 → ℂ) : φ (quadratic B u ^ k) =
      ∑ p ∈ antidiagonal k, ∑ q ∈ antidiagonal p.2,
        ((k.choose p.1 : ℂ) * (p.2.choose q.1 : ℂ)) * triple B φ p.1 q.1 q.2 u := by
  rw [quadratic, Fin.sum_univ_three, add_assoc, (Commute.all _ _).add_pow', map_sum]
  apply sum_congr rfl
  intro p _
  rw [(Commute.all _ _).add_pow', mul_sum, smul_sum, map_sum]
  apply sum_congr rfl
  intro q _
  simp only [← Nat.cast_smul_eq_nsmul ℂ, triple, Fin.prod_univ_three, exponents,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, smul_pow, mul_smul_comm, smul_mul_assoc, smul_smul,
    map_mul, map_pow, LinearMap.map_smul, smul_eq_mul]
  rw [show Matrix.vecHead (Matrix.vecTail ![q.1, q.2]) = q.2 from rfl]
  ring

theorem continuous_quadratic_pow (B : Matrix (Fin 3) (Fin 3) R) (φ : R →ₗ[ℂ] ℂ) (k : ℕ) :
    Continuous fun u => φ (quadratic B u ^ k) := by
  simp_rw [quadratic_pow_expansion B φ k]
  exact continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ =>
    (continuous_scaled_eval φ _ _).const_mul _

/-- Exact moment identity with an arbitrary linear coefficient extraction. -/
theorem avg_quadratic_pow {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (B : Matrix (Fin 3) (Fin 3) R) (φ : R →ₗ[ℂ] ℂ) (k : ℕ) (hN : k < N) :
    ((k+2).choose 2 : ℂ) * avg N ζ (fun u => φ (quadratic B u ^ k)) = φ (H B k) := by
  simp_rw [quadratic_pow_expansion B φ k]
  rw [avg_sum]
  · rw [mul_sum, H, diagSum, map_sum]
    apply sum_congr rfl
    intro p hp
    rw [avg_sum N ζ (antidiagonal p.2)
      (fun q u => ((k.choose p.1 : ℂ) * (p.2.choose q.1 : ℂ)) * triple B φ p.1 q.1 q.2 u)
      (fun q _ => (continuous_scaled_eval φ _ _).const_mul _), mul_sum, map_sum]
    apply sum_congr rfl
    intro q hq
    rw [avg_const_mul]
    have hp' := mem_antidiagonal.mp hp
    have hq' := mem_antidiagonal.mp hq
    have hs : p.1 + q.1 + q.2 = k := by omega
    have hh : ((row B 0)^p.1 * (row B 1)^q.1 * (row B 2)^q.2).IsHomogeneous (p.1 + q.1 + q.2) := by
      simpa using (((row_homogeneous B 0).pow p.1).mul ((row_homogeneous B 1).pow q.1)).mul
        ((row_homogeneous B 2).pow q.2)
    have havg : avg N ζ (triple B φ p.1 q.1 q.2) =
        (2 * (p.1.factorial : ℂ) * q.1.factorial * q.2.factorial / (p.1+q.1+q.2+2).factorial) *
          φ (D B p.1 q.1 q.2) :=
      coeff_row_average hζ φ _ _ _ _ (hs ▸ hN) hh
    rw [havg, hs]
    have hfactor := choose_factor p.1 q.1 q.2
    rw [hq', hp', hs] at hfactor
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hfactor, one_mul]
  · intro p _
    exact continuous_finsetSum _ fun q _ => (continuous_scaled_eval φ _ _).const_mul _

end TotalProduct.ThreeAverage

#print axioms TotalProduct.ThreeAverage.avg_quadratic_pow
