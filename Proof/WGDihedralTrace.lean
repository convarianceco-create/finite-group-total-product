module

public import Proof.Transpose
public import Proof.DegreeTwo
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! A factorial pairing formula for two by two trace powers in entry variables. -/
noncomputable section
namespace TotalProduct.Dihedral
open MvPolynomial Polar Finset

private abbrev EntryForms := MvPolynomial (Fin 2 × Fin 2) ℂ

/-- The two diagonal exponents followed by the two off-diagonal exponents. -/
def entryCount (a b k l : ℕ) : (Fin 2 × Fin 2) →₀ ℕ :=
  Finsupp.single (0,0) a + Finsupp.single (1,1) b +
    Finsupp.single (0,1) k + Finsupp.single (1,0) l

@[simp] theorem entryCount_00 (a b k l : ℕ) : entryCount a b k l (0,0) = a := by
  simp [entryCount]
@[simp] theorem entryCount_11 (a b k l : ℕ) : entryCount a b k l (1,1) = b := by
  simp [entryCount]
@[simp] theorem entryCount_01 (a b k l : ℕ) : entryCount a b k l (0,1) = k := by
  simp [entryCount]
@[simp] theorem entryCount_10 (a b k l : ℕ) : entryCount a b k l (1,0) = l := by
  simp [entryCount]

private theorem entryCount_eq {a b k l a' b' k' l' : ℕ} :
    entryCount a b k l = entryCount a' b' k' l' ↔ a = a' ∧ b = b' ∧ k = k' ∧ l = l' := by
  constructor
  · intro h
    exact ⟨by simpa using DFunLike.congr_fun h (0,0), by simpa using DFunLike.congr_fun h (1,1),
      by simpa using DFunLike.congr_fun h (0,1), by simpa using DFunLike.congr_fun h (1,0)⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    rfl

theorem entry_monomial (a b k l : ℕ) :
    (X (0,0)^a * X (1,1)^b) * (X (0,1)^k * X (1,0)^l) =
      (monomial (entryCount a b k l) 1 : EntryForms) := by
  simp [entryCount, X_pow_eq_monomial, monomial_mul_monomial, add_assoc]

private abbrev M := entryVars (Fin 2) ℂ

private def binomials (a b k : ℕ) : ℂ := ((a+k).choose k : ℂ) * ((b+k).choose k : ℂ)

private theorem coeff_balanced (n a b k l : ℕ) :
    (balanced2 M n).coeff (entryCount a b k l) =
      if a+b+2*k = n ∧ k = l then binomials a b k else 0 := by
  classical
  unfold balanced2
  simp only [MvPolynomial.coeff_sum]
  have hterm (p : ℕ × ℕ) (j : ℕ) (hj : j ≤ p.1) :
      ((p.1.choose j : EntryForms) * (p.2.choose j : EntryForms) *
        M 0 0 ^ (p.1-j) * M 0 1 ^ j * M 1 0 ^ j * M 1 1 ^ (p.2-j)).coeff (entryCount a b k l)
          = if p = (a+k,b+k) ∧ k = l then if j = k then binomials a b k else 0 else 0 := by
    by_cases h₂ : j ≤ p.2
    · have he :
          ((p.1.choose j : EntryForms) * (p.2.choose j : EntryForms) *
            M 0 0 ^ (p.1-j) * M 0 1 ^ j * M 1 0 ^ j * M 1 1 ^ (p.2-j)) =
            C ((p.1.choose j : ℂ) * (p.2.choose j : ℂ)) *
              monomial (entryCount (p.1-j) (p.2-j) j j) 1 := by
        rw [← entry_monomial, map_mul, map_natCast, map_natCast]
        change (_ * _ * X (0,0) ^ _ * X (0,1) ^ _ * X (1,0) ^ _ * X (1,1) ^ _) = _
        ring
      have hEq : entryCount (p.1-j) (p.2-j) j j = entryCount a b k l ↔
          p = (a+k,b+k) ∧ k = l ∧ j = k := by
        rw [entryCount_eq, Prod.ext_iff]
        omega
      simp only [he, coeff_C_mul, coeff_monomial, hEq]
      by_cases h : p = (a+k,b+k) ∧ k = l
      · rcases h with ⟨rfl,rfl⟩
        by_cases hjk : j = k
        · simp [hjk,binomials]
        · simp [hjk]
      · simp only [ite_eq_right h]
        have hn : ¬(p = (a+k,b+k) ∧ k = l ∧ j = k) := fun h' => h ⟨h'.1,h'.2.1⟩
        simp [hn]
    · rw [Nat.choose_eq_zero_of_lt (by omega : p.2 < j)]
      by_cases h : p = (a+k,b+k) ∧ k = l
      · rcases h with ⟨rfl,rfl⟩
        have hjk : j ≠ k := by intro he; exact h₂ (by rw [he]; exact Nat.le_add_left _ _)
        simp [hjk]
      · simp [h]
  have hinner (p : ℕ × ℕ) :
      (∑ j ∈ range (p.1+1), ((p.1.choose j : EntryForms) * (p.2.choose j : EntryForms) *
        M 0 0 ^ (p.1-j) * M 0 1 ^ j * M 1 0 ^ j * M 1 1 ^ (p.2-j)).coeff (entryCount a b k l)) =
          if p = (a+k,b+k) ∧ k = l then binomials a b k else 0 := by
    rw [sum_congr rfl fun j hj => hterm p j (by have := mem_range.mp hj; omega)]
    by_cases h : p = (a+k,b+k) ∧ k = l
    · rw [ite_eq_left h]
      simp only [ite_eq_left h]
      rw [sum_ite_eq']
      have hp : k < p.1+1 := by rw [h.1]; simp
      simp [hp]
    · simp [h]
  simp_rw [hinner]
  by_cases h : k = l
  · subst l
    simp only [and_true]
    rw [sum_ite_eq']
    have hs : (a+k,b+k) ∈ antidiagonal n ↔ a+b+2*k = n := by rw [mem_antidiagonal]; omega
    simp only [hs]
  · simp [h]

private theorem shift_00 (a b k l : ℕ) :
    Finsupp.single (0,0) 1 + entryCount a b k l = entryCount (a+1) b k l := by
  simp only [entryCount, Finsupp.single_add]
  abel

private theorem shift_11 (a b k l : ℕ) :
    Finsupp.single (1,1) 1 + entryCount a b k l = entryCount a (b+1) k l := by
  simp only [entryCount, Finsupp.single_add]
  abel

private theorem coeff_trace (a b k l : ℕ) (n : ℕ) (hn : 0 < n) (hsize : a+b+k+l = n) :
    (Matrix.trace (M^n)).coeff (entryCount a b k l) =
      if k = l then 2 * binomials a b k - (if 0 < a then binomials (a-1) b k else 0) -
        (if 0 < b then binomials a (b-1) k else 0) else 0 := by
  have h00 : (X (0,0) * balanced2 M (n-1)).coeff (entryCount a b k l) =
      if k = l ∧ 0 < a then binomials (a-1) b k else 0 := by
    cases a with
    | zero => simp [coeff_X_mul', Finsupp.mem_support_iff]
    | succ a =>
      rw [← shift_00, coeff_X_mul, coeff_balanced]
      by_cases h : k = l
      · subst l
        have h' : a + b + 2*k = n-1 := by omega
        simp [h']
      · simp [h]
  have h11 : (X (1,1) * balanced2 M (n-1)).coeff (entryCount a b k l) =
      if k = l ∧ 0 < b then binomials a (b-1) k else 0 := by
    cases b with
    | zero => simp [coeff_X_mul', Finsupp.mem_support_iff]
    | succ b =>
      rw [← shift_11, coeff_X_mul, coeff_balanced]
      by_cases h : k = l
      · subst l
        have h' : a + b + 2*k = n-1 := by omega
        simp [h']
      · simp [h]
  have htwo : (2 : EntryForms) = C (2 : ℂ) := by rw [map_ofNat]
  have hadd (P Q : EntryForms) :
      (P+Q).coeff (entryCount a b k l) = P.coeff (entryCount a b k l) + Q.coeff (entryCount a b k l) :=
    (lcoeff ℂ (entryCount a b k l)).map_add P Q
  rw [trace_pow_balanced2 _ hn, Matrix.trace_fin_two, htwo, add_mul, coeff_sub, coeff_C_mul]
  change _ - ((X (0,0) * balanced2 M (n-1)) + (X (1,1) * balanced2 M (n-1))).coeff _ = _
  rw [hadd, h00, h11, coeff_balanced]
  by_cases h : k = l
  · subst l
    have h' : a+b+2*k = n := by omega
    simp [h']
    ring
  · simp [h]

private theorem factorial_binomial (a k : ℕ) :
    (a.factorial : ℂ) * k.factorial * (a+k).choose k = (a+k).factorial := by
  exact_mod_cast ((mul_comm (a.factorial * k.factorial) ((a+k).choose k)).trans
    ((Nat.mul_assoc _ _ _).symm.trans (Nat.add_choose_mul_factorial_mul_factorial a k)))

private theorem factorial_shift (a k : ℕ) :
    (a.factorial : ℂ) * k.factorial * (if 0 < a then ((a-1+k).choose k : ℂ) else 0) =
      (a : ℂ) * (a+k-1).factorial := by
  cases a with
  | zero => simp
  | succ a =>
    simp only [Nat.succ_pos', ite_true, Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul,
      Nat.succ_add, Nat.cast_succ]
    calc
      _ = ((a : ℂ) + 1) * ((a.factorial : ℂ) * k.factorial * (a+k).choose k) := by ring
      _ = _ := by rw [factorial_binomial]

theorem trace_pair_unbalanced (a b k l : ℕ) (hne : k ≠ l) :
    pair (Matrix.trace (M^(a+b+k+l))) (monomial (entryCount a b k l) 1) = 0 := by
  rw [pair_monomial, coeff_trace _ _ _ _ _ (by omega) rfl, ite_eq_right hne, mul_zero, zero_mul]

/-- The weighted trace coefficient counts all cyclic words with the given transition counts. -/
theorem trace_pair_balanced (a b k : ℕ) (hk : 0 < k) :
    pair (Matrix.trace (M^(a+b+2*k))) (monomial (entryCount a b k k) 1) =
      ((a+b+2*k : ℕ) : ℂ) * k * (a+k-1).factorial * (b+k-1).factorial := by
  rw [pair_monomial, coeff_trace _ _ _ _ _ (by omega) (by omega), ite_eq_left rfl, mul_one]
  have hfact : (fact (R := ℂ) (entryCount a b k k)) =
      ((a.factorial : ℂ)*k.factorial) * ((b.factorial : ℂ)*k.factorial) := by
    simp only [fact, Fintype.prod_prod_type, Fin.prod_univ_two,
      entryCount_00, entryCount_01, entryCount_10, entryCount_11]
    ring
  rw [hfact]
  have hfac (j : ℕ) : ((j+k).factorial : ℂ) = ((j : ℂ) + k) * (j+k-1).factorial := by
    conv_lhs => rw [show j+k = (j+k-1)+1 by omega, Nat.factorial_succ]
    push_cast
    congr 1
    exact_mod_cast (show j+k-1+1 = j+k by omega)
  have hbase : ((a.factorial : ℂ)*k.factorial) * ((b.factorial : ℂ)*k.factorial) * binomials a b k =
      (a+k).factorial * ((b+k).factorial : ℂ) := by
    unfold binomials
    rw [← factorial_binomial a k, ← factorial_binomial b k]
    ring
  have hA : ((a.factorial : ℂ)*k.factorial) * ((b.factorial : ℂ)*k.factorial) *
      (if 0 < a then binomials (a-1) b k else 0) =
        (a : ℂ) * (a+k-1).factorial * (b+k).factorial := by
    rw [← factorial_shift a k, ← factorial_binomial b k]
    by_cases h : 0 < a
    · simp only [h, ite_true, binomials]
      ring
    · simp [h]
  have hB : ((a.factorial : ℂ)*k.factorial) * ((b.factorial : ℂ)*k.factorial) *
      (if 0 < b then binomials a (b-1) k else 0) =
        (a+k).factorial * ((b : ℂ) * (b+k-1).factorial) := by
    rw [← factorial_shift b k, ← factorial_binomial a k]
    by_cases h : 0 < b
    · simp only [h, ite_true, binomials]
      ring
    · simp [h]
  rw [mul_sub, mul_sub, mul_left_comm _ 2, hbase, hA, hB, hfac a, hfac b]
  push_cast
  ring

end TotalProduct.Dihedral

#print axioms TotalProduct.Dihedral.trace_pair_unbalanced
#print axioms TotalProduct.Dihedral.trace_pair_balanced

