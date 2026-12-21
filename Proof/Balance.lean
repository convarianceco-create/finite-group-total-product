module

public import Proof.Quartic

@[expose] public section

/-!
Balance of the integer weights leaves two free triples instead of three.
No exclusion of vanished rows is needed.
-/
noncomputable section
namespace TP144.Rot
open Polar Polar.Three MvPolynomial TotalProduct Finset

set_option maxHeartbeats 450000
set_option maxRecDepth 4096

theorem rows_add (m l : Counts) : rows (m+l) = rows m + rows l := by
  simp [rows, Finsupp.single_add, sum_add_distrib]

theorem cols_add (m l : Counts) : cols (m+l) = cols m + cols l := by
  simp [cols, Finsupp.single_add, sum_add_distrib]

theorem rows_single (k : Cell) (i : ℕ) :
    rows (Finsupp.single k i) = Finsupp.single k.1 i := by
  simp [rows, Finsupp.single_apply, apply_ite (Finsupp.single _)]

theorem cols_single (k : Cell) (i : ℕ) :
    cols (Finsupp.single k i) = Finsupp.single k.2 i := by
  simp [cols, Finsupp.single_apply, apply_ite (Finsupp.single _)]

lemma balanced_factor {m : Counts} {n : ℕ} (h : rowFactor n m ≠ 0) : rows m = cols m := by
  by_contra hh
  simp [rowFactor,hh] at h

lemma used {m : Counts} {k : Cell} {F : Counts → ℤ} (h : takeEntry k F m ≠ 0) :
    ∃ u : Counts, m = u + Finsupp.single k 1 ∧ F u ≠ 0 := by
  unfold takeEntry at h
  have h' := (mul_ne_zero_iff.mp h).1
  have hle : Finsupp.single k 1 ≤ m :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr
      fun hm => h' (by rw [hm, Nat.cast_zero]))
  exact ⟨m - Finsupp.single k 1,(tsub_add_cancel_of_le hle).symm, (mul_ne_zero_iff.mp h).2⟩

lemma one_balanced (m : Counts) (i : Fin 3) (h : rows m ≠ cols m) :
    oneFixed i m = 0 := by
  by_contra hne
  obtain ⟨u,rfl,hu⟩ := used (show takeEntry (i,i) (rowFactor 143) m ≠ 0 from hne)
  exact h (by rw [rows_add,cols_add,rows_single,cols_single,balanced_factor hu])

lemma two_balanced (m : Counts) (i j : Fin 3) (h : rows m ≠ cols m) :
    twoFixed i j m = 0 := by
  unfold twoFixed
  apply sub_eq_zero.mpr
  trans (0:ℤ)
  · by_contra hne
    obtain ⟨u,rfl,hu⟩ := used hne
    obtain ⟨v,rfl,hv⟩ := used hu
    exact h (by simp only [rows_add,cols_add,rows_single,cols_single,balanced_factor hv])
  · symm
    by_contra hne
    obtain ⟨u,rfl,hu⟩ := used hne
    obtain ⟨v,rfl,hv⟩ := used hu
    exact h (by simp only [rows_add,cols_add,rows_single,cols_single,balanced_factor hv]
                abel)

theorem unbalanced (m : Counts) (h : rows m ≠ cols m) : signedWeight m = 0 := by
  have h1 (i) := one_balanced m i h
  have h2 (i j) := two_balanced m i j h
  have h0 : rowFactor 144 m = 0 := by simp [rowFactor, h]
  simp [signedWeight, h0, h1, h2]

def assemble (a b c x y z u v w : ℕ) : Counts :=
  shape 0 a b c + shape 1 x y z + shape 2 u v w

lemma col_table : ∀ (i : Fin 3) (s : ZMod 3), col i s = i - (ZMod.finEquiv 3).symm s := by
  decide +kernel

theorem balance {a b c x y z u v w : ℕ} (h₁ : x + (y+z) = 24) (h₂ : u + (v+w) = 24)
    (h : rows (assemble a b c x y z u v w) = cols (assemble a b c x y z u v w)) :
    u = y ∧ v = z ∧ w = x := by
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  have c00 : col 0 0 = 0 := by decide +kernel
  have c10 : col 1 0 = 1 := by decide +kernel
  have c20 : col 2 0 = 2 := by decide +kernel
  have c01 : col 0 1 = 2 := by decide +kernel
  have c11 : col 1 1 = 0 := by decide +kernel
  have c21 : col 2 1 = 1 := by decide +kernel
  have c02 : col 0 2 = 1 := by decide +kernel
  have c12 : col 1 2 = 2 := by decide +kernel
  have c22 : col 2 2 = 0 := by decide +kernel
  simp [assemble, shape, rows_add,cols_add,rows_single,cols_single,axis,
    c00,c10,c20,c01,c11,c21,c02,c12,c22] at h0 h1
  omega


/-- The only contributing reverse pattern is the reversal of the forward one.
This uses the linear balance equations, even on a face of the simplex. -/
lemma collapse_last {a b c x y z : ℕ} (h : x + (y+z) = 24) :
    (∑ p ∈ antidiagonal 24, ∑ q ∈ antidiagonal p.2,
      signedWeight (assemble a b c x y z p.1 q.1 q.2) *
      (Q12 a b c * Q12 x y z * Q12 p.1 q.1 q.2)) =
    signedWeight (assemble a b c x y z y z x) * (Q12 a b c * Q12 x y z * Q12 y z x) := by
  have ha : (y,z+x) ∈ antidiagonal 24 := mem_antidiagonal.mpr (by dsimp; omega)
  have hb : (z,x) ∈ antidiagonal (z+x) := mem_antidiagonal.mpr rfl
  have aux (p q : ℕ × ℕ) (hp : p ∈ antidiagonal 24) (hq : q ∈ antidiagonal p.2)
      (he : signedWeight (assemble a b c x y z p.1 q.1 q.2) ≠ 0) :
      p = (y,z+x) ∧ q = (z,x) := by
    have hh := mem_antidiagonal.mp hq
    have hk : p.1 + (q.1 + q.2) = 24 := by rw [hh]; exact mem_antidiagonal.mp hp
    have hu := balance (a:=a) (b:=b) (c:=c) h hk
      (by by_contra hb'; exact he (unbalanced _ hb'))
    exact ⟨Prod.ext hu.1 (by dsimp;omega), Prod.ext hu.2.1 hu.2.2⟩
  rw [sum_eq_single_of_mem _ ha]
  · rw [sum_eq_single_of_mem (z,x) hb]
    · intro q hq hne
      by_cases he : signedWeight (assemble a b c x y z y q.1 q.2) = 0
      · exact mul_eq_zero_of_left he _
      · exact (hne (aux _ _ ha hq he).2).elim
  · intro p hp hne
    refine sum_eq_zero fun q hq => ?_
    by_cases he : signedWeight (assemble a b c x y z p.1 q.1 q.2) = 0
    · exact mul_eq_zero_of_left he _
    · exact (hne (aux _ _ hp hq he).1).elim

def partialTotal (a b c x y z : ℕ) : ℤ :=
  ∑ p ∈ antidiagonal 24, ∑ q ∈ antidiagonal p.2,
    signedWeight (assemble a b c x y z p.1 q.1 q.2) *
      (Q12 a b c * Q12 x y z * Q12 p.1 q.1 q.2)

lemma pairing_one (a b c x y z u v w : ℕ) :
    pair (monomial (shape 0 a b c) (Q12 a b c : ℂ) *
       monomial (shape 1 x y z) (Q12 x y z : ℂ) *
       monomial (shape 2 u v w) (Q12 u v w : ℂ)) weight =
    ((signedWeight (assemble a b c x y z u v w) *
      (Q12 a b c * Q12 x y z * Q12 u v w) : ℤ) : ℂ) := by
  rw [Polar.pair_comm, monomial_mul_monomial, monomial_mul_monomial, pair_monomial]
  have ht := weight_eq (assemble a b c x y z u v w)
  rw [Three.weighted, assemble] at ht
  rw [ht]
  simp only [assemble, Int.cast_mul]

lemma sum_last (a b c x y z : ℕ) :
    pair (monomial (shape 0 a b c) (Q12 a b c : ℂ) *
       monomial (shape 1 x y z) (Q12 x y z : ℂ) * block 2) weight =
    (partialTotal a b c x y z : ℂ) := by
  simp only [block_eq, diagSum, mul_sum, pair_sum, pairing_one, partialTotal, Int.cast_sum]

def term (a b c x y z : ℕ) : ℤ :=
  signedWeight (assemble a b c x y z y z x) * (Q12 a b c * Q12 x y z * Q12 y z x)

def total325 : ℤ := diagSum 24 fun a b c => diagSum 24 (term a b c)

lemma pair_second (a b c : ℕ) :
    pair (monomial (shape 0 a b c) (Q12 a b c : ℂ) * block 1 * block 2) weight =
    (diagSum (R:=ℤ) 24 (term a b c) : ℂ) := by
  rw [block_eq 1]
  simp only [diagSum, sum_mul, mul_sum, Polar.pair_sum, sum_last, Int.cast_sum]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  have h : x.1 + (y.1 + y.2) = 24 := by
    rw [mem_antidiagonal.mp hy]
    exact mem_antidiagonal.mp hx
  have he : partialTotal a b c x.1 y.1 y.2 = term a b c x.1 y.1 y.2 :=
    collapse_last h
  rw [he]

theorem pairing_total : pair weight blocks = (total325 : ℂ) := by
  rw [Polar.pair_comm, blocks_eq, block_eq 0]
  simp only [diagSum, sum_mul, Polar.pair_sum, pair_second, total325, Int.cast_sum]

theorem signed_three_total (c t : Bool) :
    (signedThree (centralZ c t) : ℂ) = (total325 : ℂ) / (3 * Nat.factorial 144) := by
  rw [signed_three, pairing_total]

theorem eval3_total_iff :
    Eval3 ↔ (total325 : ℂ) = (val3 : ℂ) * (3 * Nat.factorial 144) := by
  rw [eval3_iff, pairing_total]

end TP144.Rot
#print axioms TP144.Rot.signed_three_total
#print axioms TP144.Rot.eval3_total_iff
