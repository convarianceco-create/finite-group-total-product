module

public import Proof.WGUniformPair
public import Proof.Balance

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Integer reduction for the uniform rotation alphabet at arbitrary multiplicity. -/

noncomputable section

namespace TP144.Rot
open Polar Polar.Three MvPolynomial Finset
set_option maxHeartbeats 2500000

def fixedEntry (n : ℕ) (i : Fin 3) (m : Counts) : ℤ :=
  takeEntry (i,i) (rowFactor (n+1)) m

def fixedMinor (n : ℕ) (i j : Fin 3) (m : Counts) : ℤ :=
  takeEntry (i,i) (takeEntry (j,j) (rowFactor n)) m -
    takeEntry (i,j) (takeEntry (j,i) (rowFactor n)) m

def traceWeight (n : ℕ) (m : Counts) : ℤ :=
  3 * rowFactor (n+2) m - 2 * (fixedEntry n 0 m + fixedEntry n 1 m + fixedEntry n 2 m) +
    (fixedMinor n 0 1 m + fixedMinor n 0 2 m + fixedMinor n 1 2 m)

theorem weighted_trace (n : ℕ) (m : Counts) :
    weighted (Matrix.trace (matrix^(n+2))) m = (traceWeight n m : ℂ) := by
  have hx (i j : Fin 3) : matrix i j = X (i,j) := rfl
  have hminor (i j : Fin 3) :
      weighted (minor matrix i j * H matrix n) m = (fixedMinor n i j m : ℂ) := by
    rw [minor, sub_mul, mul_assoc, mul_assoc, weighted_sub]
    simp only [hx, weighted_X, rowFactor_eq, fixedMinor, takeEntry, Int.cast_sub, Int.cast_mul,
      Int.cast_natCast]
  have htrace : weighted (matrix.trace * H matrix (n+1)) m =
      ((fixedEntry n 0 m + fixedEntry n 1 m + fixedEntry n 2 m : ℤ) : ℂ) := by
    simp only [Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply, add_mul,
      weighted_add, hx, weighted_X, rowFactor_eq, fixedEntry, takeEntry, Int.cast_add,
      Int.cast_mul, Int.cast_natCast]
  have h2 (p : Forms) : weighted (2*p) m = 2 * weighted p m := by
    rw [two_mul, weighted_add, two_mul]
  have h3 (p : Forms) : weighted (3*p) m = 3 * weighted p m := by
    rw [show 3*p = 2*p+p by ring, weighted_add, h2]
    ring
  rw [trace_pow matrix n, mul_assoc 2, weighted_add, weighted_sub, h3, h2,
    rowFactor_eq, htrace, sec, add_mul, add_mul, weighted_add, weighted_add,
    hminor, hminor, hminor]
  simp [traceWeight]

theorem traceWeight_unbalanced (n : ℕ) (m : Counts) (hm : rows m ≠ cols m) :
    traceWeight n m = 0 := by
  have hr : rowFactor (n+2) m = 0 := by simp [rowFactor, hm]
  have hdiag (i : Fin 3) : fixedEntry n i m = 0 := by
    by_contra! h
    obtain ⟨u,rfl,hu⟩ := used h
    exact hm (by rw [rows_add,cols_add,rows_single,cols_single,balanced_factor hu])
  have hminor (i j : Fin 3) : fixedMinor n i j m = 0 := by
    unfold fixedMinor
    apply sub_eq_zero.mpr
    trans (0 : ℤ)
    · by_contra h
      obtain ⟨u,rfl,hu⟩ := used h
      obtain ⟨v,rfl,hv⟩ := used hu
      exact hm (by simp only [rows_add,cols_add,rows_single,cols_single,balanced_factor hv])
    · symm
      by_contra h
      obtain ⟨u,rfl,hu⟩ := used h
      obtain ⟨v,rfl,hv⟩ := used hu
      exact hm (by simp only [rows_add,cols_add,rows_single,cols_single,balanced_factor hv]; abel)
  simp [traceWeight, hr, hdiag, hminor]

private def uniformBlock (q : ℕ) (s : ZMod 3) : Forms :=
  (quartic (x s 0) (x s 1) (x s 2))^q

private theorem uniformBlock_eq (q : ℕ) (s : ZMod 3) :
    uniformBlock q s = diagSum (2*q) fun i j k => monomial (shape s i j k) (quartCoeff q i j k : ℂ) := by
  rw [uniformBlock, quart_pow, triPoly]
  refine congrArg (diagSum (R:=Forms) (2*q)) ?_
  funext i j k
  simp only [shape, monomial_add_single, C_mul_X_pow_eq_monomial, ← pow_mul, x, axis]

private theorem balance_uniform {q a b c x y z u v w : ℕ}
    (h₁ : x + (y+z) = 2*q) (h₂ : u + (v+w) = 2*q)
    (h : rows (assemble a b c x y z u v w) = cols (assemble a b c x y z u v w)) :
    u = y ∧ v = z ∧ w = x := by
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  have hcol : col 0 0 = 0 ∧ col 1 0 = 1 ∧ col 2 0 = 2 ∧
      col 0 1 = 2 ∧ col 1 1 = 0 ∧ col 2 1 = 1 ∧
      col 0 2 = 1 ∧ col 1 2 = 2 ∧ col 2 2 = 0 := by decide +kernel
  obtain ⟨c00,c10,c20,c01,c11,c21,c02,c12,c22⟩ := hcol
  simp [assemble, shape, rows_add, cols_add, rows_single, cols_single, axis,
    c00,c10,c20,c01,c11,c21,c02,c12,c22] at h0 h1
  omega

private def uniformTerm (q n a b c x y z : ℕ) : ℤ :=
  traceWeight n (assemble a b c x y z y z x) *
    (quartCoeff q a b c * quartCoeff q x y z * quartCoeff q y z x)

def uniformTraceSum (q n : ℕ) : ℤ := diagSum (2*q) fun a b c => diagSum (2*q) (uniformTerm q n a b c)

private theorem uniform_collapse {q n a b c x y z : ℕ} (hx : x + (y+z) = 2*q) :
    (∑ p ∈ antidiagonal (2*q), ∑ b' ∈ antidiagonal p.2,
      traceWeight n (assemble a b c x y z p.1 b'.1 b'.2) *
        (quartCoeff q a b c * quartCoeff q x y z * quartCoeff q p.1 b'.1 b'.2)) =
      uniformTerm q n a b c x y z := by
  have ha : (y,z+x) ∈ antidiagonal (2*q) := mem_antidiagonal.mpr (by dsimp; omega)
  have hb : (z,x) ∈ antidiagonal (z+x) := mem_antidiagonal.mpr rfl
  have aux (p b' : ℕ × ℕ) (hp : p ∈ antidiagonal (2*q)) (hq : b' ∈ antidiagonal p.2)
      (he : traceWeight n (assemble a b c x y z p.1 b'.1 b'.2) ≠ 0) :
      p = (y,z+x) ∧ b' = (z,x) := by
    have hk : p.1 + (b'.1 + b'.2) = 2*q := by
      rw [mem_antidiagonal.mp hq]
      exact mem_antidiagonal.mp hp
    have hu := balance_uniform hx hk
      (by by_contra hne; exact he (traceWeight_unbalanced n _ hne))
    have heq := mem_antidiagonal.mp hq
    exact ⟨Prod.ext hu.1 (by change p.2 = z+x; omega), Prod.ext hu.2.1 hu.2.2⟩
  rw [sum_eq_single_of_mem _ ha]
  · rw [sum_eq_single_of_mem (z,x) hb]
    · rfl
    · intro b' hq hne
      by_cases he : traceWeight n (assemble a b c x y z y b'.1 b'.2) = 0
      · exact mul_eq_zero_of_left he _
      · exact (hne (aux _ _ ha hq he).2).elim
  · intro p hp hne
    refine sum_eq_zero fun b' hq => ?_
    by_cases he : traceWeight n (assemble a b c x y z p.1 b'.1 b'.2) = 0
    · exact mul_eq_zero_of_left he _
    · exact (hne (aux _ _ hp hq he).1).elim

theorem uniform_pair_trace (q n : ℕ) :
    pair (Matrix.trace (matrix^(n+2))) (uniformBlocks q) = (uniformTraceSum q n : ℂ) := by
  let P := Matrix.trace (matrix^(n+2))
  let Q := quartCoeff q
  have hpair (a b c x y z u v w : ℕ) :
      pair (monomial (shape 0 a b c) (Q a b c : ℂ) *
        monomial (shape 1 x y z) (Q x y z : ℂ) *
        monomial (shape 2 u v w) (Q u v w : ℂ)) P =
        ((traceWeight n (assemble a b c x y z u v w) *
          (Q a b c * Q x y z * Q u v w) : ℤ) : ℂ) := by
    rw [Polar.pair_comm, monomial_mul_monomial, monomial_mul_monomial, pair_monomial]
    have hw := weighted_trace n (assemble a b c x y z u v w)
    rw [weighted, assemble] at hw
    change fact _ * P.coeff _ = _ at hw
    rw [hw]
    simp only [assemble, Int.cast_mul]
  have hblock : uniformBlocks q = uniformBlock q 0 * uniformBlock q 1 * uniformBlock q 2 := by
    change (∏ s : ZMod 3, uniformBlock q s) = _
    rw [← (ZMod.finEquiv 3).toEquiv.prod_comp (uniformBlock q), Fin.prod_univ_three]
    rfl
  have hlast (a b c x y z : ℕ) (h : x + (y+z) = 2*q) :
      pair (monomial (shape 0 a b c) (Q a b c : ℂ) *
        monomial (shape 1 x y z) (Q x y z : ℂ) * uniformBlock q 2) P =
        (uniformTerm q n a b c x y z : ℂ) := by
    rw [uniformBlock_eq]
    simp only [diagSum, mul_sum, Polar.pair_sum]
    rw [← uniform_collapse (n := n) (a := a) (b := b) (c := c) h]
    simp only [Int.cast_sum, Int.cast_mul]
    refine sum_congr rfl fun p _ => sum_congr rfl fun v _ => ?_
    simpa only [Int.cast_mul] using hpair a b c x y z p.1 v.1 v.2
  have hsecond (a b c : ℕ) :
      pair (monomial (shape 0 a b c) (Q a b c : ℂ) * uniformBlock q 1 * uniformBlock q 2) P =
        (diagSum (R:=ℤ) (2*q) (uniformTerm q n a b c) : ℂ) := by
    rw [uniformBlock_eq q 1]
    simp only [diagSum, mul_sum, sum_mul, Polar.pair_sum, Int.cast_sum]
    refine sum_congr rfl fun p hp => sum_congr rfl fun v hv => ?_
    apply hlast
    rw [mem_antidiagonal.mp hv]
    exact mem_antidiagonal.mp hp
  change pair P (uniformBlocks q) = _
  rw [Polar.pair_comm, hblock, uniformBlock_eq q 0]
  unfold uniformTraceSum
  simp only [diagSum, sum_mul, Polar.pair_sum, Int.cast_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun v _ => ?_
  simpa only [diagSum, Int.cast_sum] using hsecond p.1 v.1 v.2

theorem card_eq_uniform_rotation {G : Type*} [Fintype G] [DecidableEq G]
    (f : G → Symbol) (q : ℕ) (hcard : ∀ s : Symbol, Fintype.card {g // f g = s} = q) :
    Fintype.card G = 12*q := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
  simp only [hcard, sum_const, card_univ, card_symbol, smul_eq_mul]

theorem norm_bias_eq_uniform_integer {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (Y : TotalProduct.Irrep G) (hd : Y.d = 3) (b : Module.Basis (Fin 3) ℂ Y.V)
    (f : G → Symbol) (z : G → ℂ) (hz : ∀ g, ‖z g‖ = 1)
    (hr : ∀ g, LinearMap.toMatrix b b (Y.ρ g) = z g • T (rep (f g)))
    (q : ℕ) (hcard : ∀ s : Symbol, Fintype.card {g // f g = s} = q) :
    ‖Y.bias‖ = (Int.natAbs (uniformTraceSum q (12*q-2)) : ℝ) / (3 * (12*q).factorial) := by
  have hn := card_eq_uniform_rotation f q hcard
  have hp : 0 < Fintype.card G := Fintype.card_pos
  have he : 12*q = (12*q-2)+2 := by omega
  have h := uniform_pair_trace q (12*q-2)
  rw [← he] at h
  rw [norm_bias_eq_uniform_blocks Y hd b f z hz hr q hcard, hn, h, Complex.norm_intCast,
    Nat.cast_natAbs, Int.cast_abs]

end TP144.Rot

#print axioms TP144.Rot.weighted_trace
#print axioms TP144.Rot.uniform_pair_trace
#print axioms TP144.Rot.norm_bias_eq_uniform_integer
