module

public import Proof.ThreeRecurrence
public import Proof.Transpose
public import Mathlib.Algebra.MvPolynomial.Equiv

@[expose] public section

/-!
# Balanced entry coefficients

The second use of transposition is over a polynomial coefficient ring.
It removes both the matrix-entry coefficients and the row variables.
-/

noncomputable section
namespace Polar.Three
open MvPolynomial Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

abbrev Cell := Fin 3 × Fin 3
abbrev Counts := Cell →₀ ℕ

def rows (m : Counts) : Fin 3 →₀ ℕ := ∑ k, Finsupp.single k.1 (m k)
def cols (m : Counts) : Fin 3 →₀ ℕ := ∑ k, Finsupp.single k.2 (m k)

variable {R : Type*} [CommRing R]
local notation "V" => MvPolynomial (Fin 3) R
local notation "E" => MvPolynomial Cell R

def rowMap (i : Fin 3) (k : Cell) : V :=
  if i = k.1 then X k.2 else 0

lemma row_transpose (i : Fin 3) :
    (commAlgEquiv R (Fin 3) Cell) (row (entryVars (Fin 3) R) i) =
    substLin (rowMap (R:=R)) (X i) := by
  rw [substLin_X, Fintype.sum_prod_type]
  simp only [rowMap, apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Fin.sum_univ_three, row, entryVars, Matrix.of_apply, map_add, map_mul,
    commAlgEquiv_C_X, commAlgEquiv_X]
  ring

lemma column_form (k : Cell) :
    (∑ i, C (rowMap (R:=R) i k) * X i) = C (X k.2 : V) * X k.1 := by
  simp [rowMap, apply_ite C, ite_mul]

lemma column_product (m : Counts) :
    (∏ k, (∑ i, C (rowMap (R:=R) i k) * X i) ^ m k) =
       monomial (rows m) (monomial (cols m) 1 : V) := by
  simp_rw [column_form, mul_pow, ← map_pow]
  rw [Finset.prod_mul_distrib, ← map_prod]
  simp_rw [X_pow_eq_monomial]
  rw [← monomial_sum_one, ← monomial_sum_one]
  change monomial 0 _ * _ = _
  rw [monomial_mul_monomial, zero_add, mul_one]
  rfl

lemma fact_C (m : Counts) :
    fact (R:=V) m = C (fact (R:=R) m) := by
  simp [fact, map_prod]

lemma fact_C3 (m : Fin 3 →₀ ℕ) :
    fact (R:=V) m = C (fact (R:=R) m) := by
  simp [fact, map_prod]

lemma coeff_swap (p : MvPolynomial (Fin 3) E) (a : Fin 3 →₀ ℕ) (m : Counts) :
    ((commAlgEquiv R (Fin 3) Cell p).coeff m).coeff a = (p.coeff a).coeff m := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial u q =>
    induction q using MvPolynomial.induction_on' with
    | add x y hx hy => simp [hx, hy]
    | monomial v c =>
      have hs : commAlgEquiv R (Fin 3) Cell (monomial u (monomial v c)) =
          monomial v (monomial u c) := AddMonoidAlgebra.commAlgEquiv_single_single (R:=R) u v c
      rw [hs, coeff_monomial, coeff_monomial]
      split_ifs <;> simp_all [coeff_monomial]

lemma diag_monomial (r s t : ℕ) :
    (monomial (idx r s t) (1 : V)) =
    X (0 : Fin 3) ^ r * X 1 ^ s * X 2 ^ t := by
  simp only [X_pow_eq_monomial, monomial_mul_monomial, one_mul, idx]

theorem D_entry (m : Counts) (r s t : ℕ) :
    fact m * (D (entryVars (Fin 3) R) r s t).coeff m =
      if rows m = idx r s t ∧ cols m = idx r s t then
        fact (R:=R) (idx r s t) else 0 := by
  let a := idx r s t
  let B := entryVars (Fin 3) R
  have hs := coeff_substLin (rowMap (R:=R)) (monomial a 1) m
  rw [fact_C, column_product, pair_monomial, fact_C3] at hs
  have ht : substLin (rowMap (R:=R)) (monomial a 1) =
      commAlgEquiv R (Fin 3) Cell ((row B 0)^r * (row B 1)^s * (row B 2)^t) := by
    rw [diag_monomial, map_mul, map_mul, map_pow, map_pow, map_pow]
    simp only [map_mul, map_pow, row_transpose, B]
  rw [ht] at hs
  have hh := congrArg (fun p : V => p.coeff a) hs
  rw [coeff_C_mul, coeff_swap, coeff_monomial] at hh
  change fact m * (((row B 0)^r * (row B 1)^s * (row B 2)^t).coeff a).coeff m = _
  rw [hh]
  by_cases h : rows m = a
  · rw [ite_eq_left h.symm, mul_one, coeff_C_mul, coeff_monomial]
    simp [h, a]
  · simp [Ne.symm h, h, a]


/-- A balanced monomial contributes once, at precisely its own row counts. -/
lemma idx_iff (u : Fin 3 →₀ ℕ) (r s t : ℕ) :
    u = idx r s t ↔ u 0 = r ∧ u 1 = s ∧ u 2 = t := by
  constructor
  · rintro rfl
    simp [idx]
  · rintro ⟨h0,h1,h2⟩
    ext i
    fin_cases i <;> simp [idx,h0,h1,h2]

def total (m : Counts) : ℕ := rows m 0 + (rows m 1 + rows m 2)

lemma collapse (m : Counts) (n : ℕ) :
    (∑ a ∈ antidiagonal n, ∑ b ∈ antidiagonal a.2,
      if rows m = idx a.1 b.1 b.2 ∧ cols m = idx a.1 b.1 b.2
      then fact (R:=R) (idx a.1 b.1 b.2) else 0) =
    if rows m = cols m ∧ total m = n then fact (R:=R) (rows m) else 0 := by
  let r := rows m
  have haux (a : ℕ × ℕ) (ha : a ∈ antidiagonal n)
      (b : ℕ × ℕ) (hb : b ∈ antidiagonal a.2)
      (h : rows m = idx a.1 b.1 b.2 ∧ cols m = idx a.1 b.1 b.2) :
      (rows m = cols m ∧ total m = n) ∧
      a = (r 0, r 1 + r 2) ∧ b = (r 1, r 2) := by
    have hab := mem_antidiagonal.mp ha
    have hbb := mem_antidiagonal.mp hb
    have hh := (idx_iff _ _ _ _).mp h.1
    exact ⟨⟨h.1.trans h.2.symm, by unfold total; omega⟩,
      Prod.ext hh.1.symm (by dsimp [r]; omega),
      Prod.ext hh.2.1.symm hh.2.2.symm⟩
  split
  · rename_i h
    have ha : (r 0, r 1+r 2) ∈ antidiagonal n := mem_antidiagonal.mpr h.2
    have hb : (r 1, r 2) ∈ antidiagonal (r 1+r 2) := mem_antidiagonal.mpr rfl
    rw [sum_eq_single_of_mem _ ha]
    · rw [sum_eq_single_of_mem (r 1, r 2) hb]
      · have hh : rows m = idx (r 0) (r 1) (r 2) := (idx_iff _ _ _ _).mpr ⟨rfl, rfl, rfl⟩
        simp [← hh, ← h.1]
      · exact fun b hbb hne => ite_eq_right fun hh => hne (haux _ ha b hbb hh).2.2
    · intro a haa hne
      exact sum_eq_zero fun b hbb => ite_eq_right fun hh => hne (haux a haa b hbb hh).2.1
  · rename_i h
    exact sum_eq_zero fun a ha => sum_eq_zero fun b hb =>
      ite_eq_right fun hh => h (haux a ha b hb hh).1

theorem H_entry (m : Counts) (n : ℕ) :
    fact m * (H (entryVars (Fin 3) R) n).coeff m =
      if rows m = cols m ∧ total m = n then fact (R:=R) (rows m) else 0 := by
  simp only [H, diagSum, MvPolynomial.coeff_sum, mul_sum, D_entry]
  exact collapse m n

/-- Labelled coefficient. The factorial is over entries, not letters. -/
def weighted (p : E) (m : Counts) : R := fact m * p.coeff m

theorem weighted_add (p q : E) (m : Counts) :
    weighted (p+q) m = weighted p m + weighted q m := by simp [weighted, mul_add]

theorem weighted_sub (p q : E) (m : Counts) :
    weighted (p-q) m = weighted p m - weighted q m := by simp [weighted, mul_sub]

theorem weighted_X (k : Cell) (p : E) (m : Counts) :
    weighted (X k * p) m = (m k : R) * weighted p (m - Finsupp.single k 1) := by
  by_cases h : m k = 0
  · simp [weighted, coeff_X_mul', Finsupp.mem_support_iff, h]
  · have hle : Finsupp.single k 1 ≤ m :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h)
    have hx := fact_step (R:=R) (m-Finsupp.single k 1) k
    rw [tsub_add_cancel_of_le hle, Finsupp.tsub_apply, Finsupp.single_eq_same,
      ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)] at hx
    simp [weighted, coeff_X_mul', Finsupp.mem_support_iff, h,hx,mul_assoc]

theorem weighted_H (n : ℕ) (m : Counts) :
    weighted (H (entryVars (Fin 3) R) n) m =
    if rows m = cols m ∧ total m = n then fact (R:=R) (rows m) else 0 :=
  H_entry _ _

end Polar.Three
#print axioms Polar.Three.H_entry
#print axioms Polar.Three.weighted_X
