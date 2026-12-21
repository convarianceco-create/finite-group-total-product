module

public import Proof.KernelFactorials
public import Proof.WGSpinTetraIntegral

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Clear one common odd-factorial denominator before summing the tetrahedral moments. -/
namespace TP144.Qu.Kernel
open Finset TotalProduct TotalProduct.KernelArithmetic

def monomialNumerator (a b : ℕ) : ℕ :=
  ∑ j ∈ range (b+1),
    cachedChoose b j * (cachedOddProduct (a+j))^2 * cachedOddProduct (a+(b-j)) *
      2^(b-j) * (cachedFactorial (2*(a+j)+(b-j)) / cachedFactorial (2*(a+j)))

theorem monomialNumerator_eq (a b : ℕ) :
    monomialNumerator a b = monomialMomentNumerator a b := by
  unfold monomialNumerator monomialMomentNumerator
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ b := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [cachedChoose_eq hj',cachedOddProduct_eq,cachedOddProduct_eq,
    cachedFactorial_eq,cachedFactorial_eq,← Nat.ascFactorial_eq_div]

private theorem oddProduct_dvd {m n : ℕ} (h : m ≤ n) : oddProduct m ∣ oddProduct n := by
  induction h with
  | refl => exact dvd_rfl
  | step _ ih =>
    rw [oddProduct_succ]
    exact ih.trans (dvd_mul_left _ _)

private theorem cast_oddQuotient {m n : ℕ} (h : m ≤ n) :
    ((cachedOddProduct n / cachedOddProduct m : ℕ) : ℚ) =
      (oddProduct n : ℚ) / (oddProduct m : ℚ) := by
  rw [cachedOddProduct_eq,cachedOddProduct_eq]
  apply (eq_div_iff (by exact_mod_cast (oddProduct_pos m).ne')).mpr
  exact_mod_cast Nat.div_mul_cancel (oddProduct_dvd h)

def scaledComplement (lookup : ℕ → ℕ → ℕ) (limit a b : ℕ) : ℤ :=
  ∑ j ∈ range (b+1), (-1:ℤ)^j * (cachedChoose b j : ℤ) * lookup a j *
    ((cachedOddProduct limit / cachedOddProduct (3*a+2*j+1) : ℕ) : ℤ)

private theorem scaledComplement_cast (lookup : ℕ → ℕ → ℕ)
    (hlookup : ∀ a b, lookup a b = monomialNumerator a b) {limit a b : ℕ}
    (h : 3*a+2*b+1 ≤ limit) :
    (scaledComplement lookup limit a b : ℚ) =
      (oddProduct limit : ℚ) * complementMoment monomialMoment a b := by
  unfold scaledComplement complementMoment
  rw [Int.cast_sum,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ b := Nat.le_of_lt_succ (mem_range.mp hj)
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  rw [cachedChoose_eq hj',hlookup,monomialNumerator_eq,cast_oddQuotient (by omega)]
  unfold monomialMoment
  ring

private def tetraAddend (lookup : ℕ → ℕ → ℕ) (r j : ℕ) : ℤ :=
  let value := scaledComplement lookup (11*r+1)
  (cachedChoose (2*r-1) j : ℤ) * 4^j *
    ((1+22*(r : ℤ)) * value (r+j) (2*(2*r-1-j)+2) -
      8*(r : ℤ) * value (r+j) (2*(2*r-1-j)+1) +
      (4+72*(r : ℤ)) * value (r+j+1) (2*(2*r-1-j)))

def tetraNumerator (lookup : ℕ → ℕ → ℕ) (r : ℕ) : ℤ :=
  ∑ j ∈ range (2*r), tetraAddend lookup r j

def tetraChunk (lookup : ℕ → ℕ → ℕ) (r lo len : ℕ) : ℤ :=
  ∑ j ∈ range len, tetraAddend lookup r (lo+j)

theorem tetraNumerator_eq_chunk (lookup : ℕ → ℕ → ℕ) (r : ℕ) :
    tetraNumerator lookup r = tetraChunk lookup r 0 (2*r) := by
  simp only [tetraNumerator, tetraChunk, Nat.zero_add]

theorem tetraChunk_append (lookup : ℕ → ℕ → ℕ) (r lo a b : ℕ) :
    tetraChunk lookup r lo (a+b) =
      tetraChunk lookup r lo a + tetraChunk lookup r (lo+a) b := by
  unfold tetraChunk
  rw [Finset.sum_range_add]
  simp only [Nat.add_assoc]

theorem tetraNumerator_cast (lookup : ℕ → ℕ → ℕ)
    (hlookup : ∀ a b, lookup a b = monomialNumerator a b) (r : ℕ) :
    (tetraNumerator lookup r : ℚ) = (oddProduct (11*r+1) : ℚ)*tetraMoment r := by
  unfold tetraNumerator tetraAddend tetraMoment tetraMomentSum
  rw [Int.cast_sum,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have ha : j < 2*r := mem_range.mp hj
  have hb : j ≤ 2*r-1 := by omega
  have h₀ : 3*(r+j)+2*(2*(2*r-1-j)+2)+1 ≤ 11*r+1 := by omega
  have h₁ : 3*(r+j)+2*(2*(2*r-1-j)+1)+1 ≤ 11*r+1 := by omega
  have h₂ : 3*(r+j+1)+2*(2*(2*r-1-j))+1 ≤ 11*r+1 := by omega
  push_cast
  rw [cachedChoose_eq hb,scaledComplement_cast lookup hlookup h₀,
    scaledComplement_cast lookup hlookup h₁,scaledComplement_cast lookup hlookup h₂]
  ring

theorem halfLoad_of_exact_numerator (lookup : ℕ → ℕ → ℕ)
    (hlookup : ∀ a b, lookup a b = monomialNumerator a b) {r : ℕ} (hr : 0 < r)
    {num : ℤ} (hnum : tetraNumerator lookup r = num) :
    tetraHalfLoad r (tetraMoment r) =
      (3:ℚ)^(9*r)*num / ((oddProduct (11*r+1) : ℚ)*(2*16^(2*r))) := by
  have hn : 0 ≤ tetraMoment r := by exact_mod_cast tetraMoment_nonneg r hr
  have hD : (oddProduct (11*r+1) : ℚ) ≠ 0 := by
    exact_mod_cast (oddProduct_pos (11*r+1)).ne'
  have hm := tetraNumerator_cast lookup hlookup r
  rw [hnum] at hm
  have hh : tetraMoment r = (num : ℚ) / (oddProduct (11*r+1) : ℚ) := by
    apply (eq_div_iff hD).mpr
    simpa only [mul_comm (tetraMoment r)] using hm.symm
  rw [tetraHalfLoad,abs_of_nonneg hn,hh,mul_div_assoc,div_div,← mul_div_assoc]

end TP144.Qu.Kernel

#print axioms TP144.Qu.Kernel.monomialNumerator_eq
#print axioms TP144.Qu.Kernel.tetraNumerator_cast
#print axioms TP144.Qu.Kernel.halfLoad_of_exact_numerator
