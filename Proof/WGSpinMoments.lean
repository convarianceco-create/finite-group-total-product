module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Exact moments of the squared coordinates of a uniform direction in three dimensions. -/
noncomputable section
namespace TP144.Qu
open MvPolynomial Finset

abbrev SquarePoly := MvPolynomial (Fin 3) ℂ

def oddProduct (n : ℕ) : ℕ := (2*n-1).doubleFactorial

@[simp] theorem oddProduct_zero : oddProduct 0 = 1 := rfl

theorem oddProduct_succ (n : ℕ) : oddProduct (n+1) = (2*n+1) * oddProduct n := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold oddProduct
    rw [show 2*(n+1+1)-1 = (2*(n+1)-1)+2 by omega, Nat.doubleFactorial_add_two]
    congr 1

theorem oddProduct_pos (n : ℕ) : 0 < oddProduct n := Nat.doubleFactorial_pos _

theorem factorial_even (n : ℕ) : (2*n).factorial = 2^n * n.factorial * oddProduct n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega, Nat.factorial_succ, Nat.factorial_succ, ih,
      oddProduct_succ, Nat.factorial_succ, pow_succ]
    ring

def momentWeight (m : Fin 3 →₀ ℕ) : ℂ := ∏ i, (oddProduct (m i) : ℂ)

private def momentCombination (normalized : Bool) : ((Fin 3 →₀ ℕ) →₀ ℂ) →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ fun m =>
    momentWeight m / (if normalized then (oddProduct (m.degree+1) : ℂ) else 1)

def moment (normalized : Bool) : SquarePoly →ₗ[ℂ] ℂ where
  toFun p := momentCombination normalized p.coeff
  map_add' p q := map_add (momentCombination normalized) p.coeff q.coeff
  map_smul' c p := by
    change momentCombination normalized (c • p.coeff) = c • momentCombination normalized p.coeff
    exact map_smul (momentCombination normalized) c p.coeff

@[simp] theorem moment_monomial (b : Bool) (m : Fin 3 →₀ ℕ) (c : ℂ) :
    moment b (monomial m c) =
      c * (momentWeight m / (if b then (oddProduct (m.degree+1) : ℂ) else 1)) := by
  change momentCombination b (Finsupp.single m c) = _
  rw [momentCombination, Finsupp.linearCombination_single, smul_eq_mul]

theorem moment_normalize (p : SquarePoly) {d : ℕ} (hd : p.IsHomogeneous d) :
    moment true p = moment false p / (oddProduct (d+1) : ℂ) := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, moment_monomial, Bool.false_eq_true, ↓reduceIte, div_one, sum_div, ← mul_div_assoc]
  refine sum_congr rfl fun m hm => ?_
  rw [Finsupp.degree_apply, hd.degree_eq_sum_deg_support hm]

theorem momentWeight_step (m : Fin 3 →₀ ℕ) (i : Fin 3) :
    momentWeight (m + Finsupp.single i 1) = (2*(m i : ℂ)+1) * momentWeight m := by
  unfold momentWeight
  rw [← mul_prod_erase _ _ (mem_univ i)]
  conv_rhs => rw [← mul_prod_erase _ _ (mem_univ i)]
  have he : ∏ j ∈ univ.erase i, (oddProduct ((m + Finsupp.single i 1 : Fin 3 →₀ ℕ) j) : ℂ) =
      ∏ j ∈ univ.erase i, (oddProduct (m j) : ℂ) := by
    refine prod_congr rfl fun j hj => ?_
    simp [(mem_erase.mp hj).1.symm]
  rw [he]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, oddProduct_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, mul_assoc]

def sumCoordinates : SquarePoly := ∑ i, X i

theorem moment_sumCoordinates_mul (p : SquarePoly) : moment true (sumCoordinates * p) = moment true p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add]
  | monomial m c =>
    have hdeg (i : Fin 3) : (m + Finsupp.single i 1).degree = m.degree + 1 := by
      rw [map_add, Finsupp.degree_single]
    have hf (i : Fin 3) : moment true (X i * monomial m c) =
        (2*(m i : ℂ)+1) * (c * momentWeight m / (oddProduct (m.degree+2) : ℂ)) := by
      rw [X, monomial_mul_monomial, one_mul, add_comm (Finsupp.single i 1), moment_monomial,
        ite_eq_left rfl, hdeg, momentWeight_step]
      ring
    rw [sumCoordinates, sum_mul, map_sum]
    simp_rw [hf]
    rw [← sum_mul, moment_monomial, ite_eq_left rfl,
      show ∑ i : Fin 3, (2*(m i : ℂ)+1) = 2*(m.degree : ℂ)+3 by
        rw [Finsupp.degree_eq_sum]
        push_cast
        simp [sum_add_distrib, mul_sum],
      show m.degree+2 = (m.degree+1)+1 by omega, oddProduct_succ,
      show 2*(m.degree+1)+1 = 2*m.degree+3 by omega]
    push_cast
    have hn : (2*(m.degree : ℂ)+3) ≠ 0 := by exact_mod_cast (show 2*m.degree+3 ≠ 0 by omega)
    rw [← mul_div_assoc, mul_div_mul_left _ _ hn, mul_div_assoc]

end TP144.Qu

#print axioms TP144.Qu.factorial_even
#print axioms TP144.Qu.moment_normalize
#print axioms TP144.Qu.moment_sumCoordinates_mul
