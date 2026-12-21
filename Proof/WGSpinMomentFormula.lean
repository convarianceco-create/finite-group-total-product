module

public import Proof.WGSpinSimplex
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Rat.Cast.CharZero

@[expose] public section

/-! A sum of `b + 1` integer terms for the moment of `(xyz)^a (xy+xz+yz)^b`. -/
namespace TP144.Qu
open Finset MvPolynomial

def monomialMomentNumerator (a b : ℕ) : ℕ :=
  ∑ j ∈ range (b+1), b.choose j * oddProduct (a+j)^2 * oddProduct (a+(b-j)) *
    2^(b-j) * (2*(a+j)+1).ascFactorial (b-j)

def monomialMoment (a b : ℕ) : ℚ :=
  (monomialMomentNumerator a b : ℚ) / (oddProduct (3*a+2*b+1) : ℚ)

noncomputable section

private theorem moment_twoPower (k : ℕ) (m : Fin 3 →₀ ℕ) :
    moment false ((X 0+X 1)^k * monomial m 1) =
      (2:ℂ)^k * ((m 0+m 1+1).ascFactorial k : ℂ) * momentWeight m := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    have hshift (i : Fin 3) : (X i : SquarePoly) * ((X 0+X 1)^k * monomial m 1) =
        (X 0+X 1)^k * monomial (m+Finsupp.single i 1) 1 := by
      rw [mul_left_comm, show (X i : SquarePoly) = monomial (Finsupp.single i 1) 1 from rfl,
        monomial_mul_monomial, one_mul, add_comm (Finsupp.single i 1)]
    have h₀ : (m+Finsupp.single 0 1 : Fin 3 →₀ ℕ) 0 + (m+Finsupp.single 0 1 : Fin 3 →₀ ℕ) 1 + 1 =
        (m 0+m 1+1)+1 := by simp; omega
    have h₁ : (m+Finsupp.single 1 1 : Fin 3 →₀ ℕ) 0 + (m+Finsupp.single 1 1 : Fin 3 →₀ ℕ) 1 + 1 =
        (m 0+m 1+1)+1 := by simp; omega
    have hm : (m 0+m 1+1 : ℂ) * (((m 0+m 1+1)+1).ascFactorial k : ℂ) =
        ((m 0+m 1+1).ascFactorial (k+1) : ℂ) := by
      have hn := Nat.succ_ascFactorial (m 0+m 1+1) k
      rw [← Nat.ascFactorial_succ] at hn
      exact_mod_cast hn
    rw [pow_succ', mul_assoc, add_mul, map_add, hshift 0, hshift 1, ih, ih, h₀, h₁,
      momentWeight_step, momentWeight_step, pow_succ]
    linear_combination 2*(2:ℂ)^k*momentWeight m * hm

private theorem moment_pairwise_term (a b j : ℕ) :
    moment false (triple^a * ((X 0*X 1)^j * (X 2*(X 0+X 1))^(b-j))) =
      ((oddProduct (a+j)^2 * oddProduct (a+(b-j)) * 2^(b-j) *
        (2*(a+j)+1).ascFactorial (b-j) : ℕ) : ℂ) := by
  let m : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a+j,a+j,a+(b-j)]
  have hmon : triple^a * (X 0*X 1)^j * (X 2)^(b-j) = monomial m (1 : ℂ) := by
    simp only [triple, mul_pow, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    apply congrArg (fun e => monomial e (1 : ℂ))
    ext i
    fin_cases i <;> simp [m]
  rw [mul_pow (X (2 : Fin 3)) (X 0+X 1), ← mul_assoc (triple^a), ← mul_assoc,
    mul_comm _ ((X 0+X 1)^(b-j)), hmon, moment_twoPower]
  simp [momentWeight, Fin.prod_univ_three, m, show (a+j)+(a+j)+1 = 2*(a+j)+1 by omega]
  ring

theorem monomialMoment_correct (a b : ℕ) :
    (monomialMoment a b : ℂ) = moment true (triple^a * pairwise^b) := by
  rw [moment_normalize _ ((triple_homogeneous.pow a).mul (pairwise_homogeneous.pow b)), monomialMoment]
  push_cast
  congr 1
  rw [show pairwise = X 0*X 1 + X 2*(X 0+X 1) by unfold pairwise; ring,
    add_pow, mul_sum, map_sum, monomialMomentNumerator]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, mul_comm _ (b.choose j : SquarePoly), ← map_natCast C, C_mul', map_smul,
    smul_eq_mul, moment_pairwise_term]
  push_cast
  ring

end
end TP144.Qu

#print axioms TP144.Qu.monomialMoment_correct
