module

public import Proof.WGDihedralFactors
public import Proof.WGDihedralTrace

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Exact coefficient formulas for the degree-two bias of a projective dihedral representation. -/
noncomputable section
namespace TotalProduct.Dihedral
open MvPolynomial Polar Finset

def rootSign (m : ℕ) : ℤ := -(-1)^m

def blockCoefficient (m q j : ℕ) : ℤ := rootSign m^(q-j) * q.choose j

/-- The factorial sum for the diagonal block at even multiplicity. -/
def radialNumerator (m r : ℕ) : ℤ :=
  ∑ j ∈ range (2*r+1), blockCoefficient m (2*r) j *
    (m*r + m*j - 1).factorial * (m*r + m*(2*r-j) - 1).factorial

private theorem binary_expand (m q : ℕ) (i j : Fin 2 × Fin 2) :
    ((X i : Forms)^m - (-X j)^m)^q =
      ∑ s ∈ range (q+1), C (blockCoefficient m q s : ℂ) * (X i^(m*s) * X j^(m*(q-s))) := by
  have h : -(-(X j : Forms))^m = C (rootSign m : ℂ) * (X j)^m := by
    rw [rootSign, Int.cast_neg, Int.cast_pow, Int.cast_neg, Int.cast_one, map_neg, map_pow, map_neg, map_one]
    calc
      -(-(X j : Forms))^m = -(((-1 : Forms) * X j)^m) := by rw [neg_one_mul]
      _ = _ := by rw [mul_pow, neg_mul]
  rw [sub_eq_add_neg, h, add_pow]
  refine sum_congr rfl fun s _ => ?_
  simp only [blockCoefficient, Int.cast_mul, Int.cast_pow, Int.cast_natCast, map_mul, map_pow, map_natCast,
    mul_pow, pow_mul]
  ring

private theorem blocks_expansion (m q : ℕ) :
    blocks m q = ∑ i ∈ range (q+1), ∑ j ∈ range (q+1),
      C ((blockCoefficient m q i : ℂ) * (blockCoefficient m q j : ℂ)) *
        monomial (entryCount (m*i) (m*(q-i)) (m*j) (m*(q-j))) 1 := by
  unfold blocks
  rw [binary_expand, binary_expand, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← entry_monomial, map_mul]
  ring

private abbrev tracePower (n : ℕ) := Matrix.trace ((entryVars (Fin 2) ℂ)^n)

private theorem pair_expansion (m q : ℕ) :
    pair (tracePower (2*m*q)) (blocks m q) = ∑ i ∈ range (q+1), ∑ j ∈ range (q+1),
      ((blockCoefficient m q i : ℂ) * (blockCoefficient m q j : ℂ)) *
        pair (tracePower (2*m*q)) (monomial (entryCount (m*i) (m*(q-i)) (m*j) (m*(q-j))) 1) := by
  rw [blocks_expansion, Polar.pair_comm (tracePower _), pair_sum]
  simp_rw [pair_sum, pair_cmul, Polar.pair_comm (monomial _ (1 : ℂ))]

private theorem entry_size (m q i j : ℕ) (hi : i ≤ q) (hj : j ≤ q) :
    m*i + m*(q-i) + m*j + m*(q-j) = 2*m*q := by
  calc
    _ = m * (i+(q-i)) + m * (j+(q-j)) := by ring
    _ = _ := by rw [Nat.add_sub_cancel' hi, Nat.add_sub_cancel' hj]; ring

/-- Odd multiplicity gives zero because the two off-diagonal counts cannot match. -/
theorem pair_blocks_odd {m q : ℕ} (hm : 0 < m) (hq : Odd q) :
    pair (tracePower (2*m*q)) (blocks m q) = 0 := by
  rw [pair_expansion]
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
  have hi' : i ≤ q := by have := mem_range.mp hi; omega
  have hj' : j ≤ q := by have := mem_range.mp hj; omega
  have hne : m*j ≠ m*(q-j) := by
    intro he
    have hj := Nat.eq_of_mul_eq_mul_left hm he
    obtain ⟨t,ht⟩ := hq
    omega
  rw [← entry_size m q i j hi' hj', trace_pair_unbalanced _ _ _ _ hne, mul_zero]

theorem pair_blocks_even {m r : ℕ} (hm : 0 < m) (hr : 0 < r) :
    pair (tracePower (4*(m*r))) (blocks m (2*r)) =
      ((4*(m*r) : ℕ) : ℂ) * (m*r) * (blockCoefficient m (2*r) r : ℂ) *
        (radialNumerator m r : ℂ) := by
  have hn : 4*(m*r) = 2*m*(2*r) := by ring
  rw [hn, pair_expansion, radialNumerator, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ 2*r := by have := mem_range.mp hi; omega
  rw [sum_eq_single r]
  · rw [show 2*r-r = r by omega, ← entry_size m (2*r) i r hi' (by omega),
      show 2*r-r = r by omega,
      show m*i + m*(2*r-i) + m*r + m*r = m*i + m*(2*r-i) + 2*(m*r) by ring,
      trace_pair_balanced _ _ _ (Nat.mul_pos hm hr)]
    have hsize : m*i + m*(2*r-i) + 2*(m*r) = 2*m*(2*r) := by
      rw [← entry_size m (2*r) i r hi' (by omega), show 2*r-r = r by omega]
      ring
    rw [hsize]
    push_cast
    ring
  · intro j hj hjr
    have hj' : j ≤ 2*r := by have := mem_range.mp hj; omega
    have hne : m*j ≠ m*(2*r-j) := by
      intro he
      have hj := Nat.eq_of_mul_eq_mul_left hm he
      omega
    rw [← entry_size m (2*r) i j hi' hj', trace_pair_unbalanced _ _ _ _ hne, mul_zero]
  · intro hn
    exact (hn (mem_range.mpr (by omega))).elim

theorem norm_blockCoefficient (m q j : ℕ) :
    ‖(blockCoefficient m q j : ℂ)‖ = q.choose j := by
  simp [blockCoefficient, rootSign, norm_pow]

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Either the dihedral multiplicity is odd and the actual bias vanishes, or the
bias is given by one integer factorial sum. -/
theorem projective_dihedral_bias (X : Irrep G) (hd : X.d = 2)
    {m : ℕ} [NeZero m] (hm : 3 ≤ m) (h : Nonempty ((G ⧸ X.scalarSubgroup) ≃* DihedralGroup m)) :
    X.bias = 0 ∨ ∃ r : ℕ, 0 < r ∧ Fintype.card G = 4*(m*r) ∧
      ‖X.bias‖ = ((2*r).choose r : ℝ) * (m*r) * |(radialNumerator m r : ℝ)| /
        (2 * ((4*(m*r)-1).factorial : ℝ)) := by
  obtain ⟨q,hq,hn,hpair⟩ := norm_bias_eq_blocks_of_projective_dihedral X hd hm h
  rcases Nat.even_or_odd q with he | ho
  · obtain ⟨r,he⟩ := he
    have hr : 0 < r := by omega
    have hqe : q = 2*r := by omega
    rw [hqe] at hn hpair
    have hsize : 2*m*(2*r) = 4*(m*r) := by ring
    rw [hsize, pair_blocks_even (by omega : 0 < m) hr] at hpair
    refine Or.inr ⟨r,hr,hn.trans hsize,?_⟩
    have hs : 0 < 4*(m*r) := by positivity
    have hf : ((4*(m*r)).factorial : ℝ) = ((4*(m*r) : ℕ) : ℝ) * (4*(m*r)-1).factorial := by
      conv_lhs => rw [show 4*(m*r) = (4*(m*r)-1)+1 by omega, Nat.factorial_succ]
      push_cast
      congr 1
      exact_mod_cast (show 4*(m*r)-1+1 = 4*(m*r) by omega)
    rw [hpair]
    simp only [norm_mul, Complex.norm_natCast]
    rw [norm_blockCoefficient, Complex.norm_intCast, hf]
    field_simp
  · left
    rw [pair_blocks_odd (by omega) ho, norm_zero, zero_div, norm_eq_zero] at hpair
    exact hpair

end TotalProduct.Dihedral

#print axioms TotalProduct.Dihedral.pair_blocks_odd
#print axioms TotalProduct.Dihedral.pair_blocks_even
#print axioms TotalProduct.Dihedral.projective_dihedral_bias

