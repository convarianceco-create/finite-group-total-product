module

public import Proof.WGThreeOrder21Matrix
public import Proof.WGThreeSeventhBlock
public import Proof.WGThreeSmallCounts
public import Proof.Upper

@[expose] public section

/-! Exact evaluation of the degree-three bias at order 21. -/
namespace TP144.Rot
open Polar Polar.Three MvPolynomial Finset TotalProduct

namespace Order21

def degrees (j : Fin 6) : Fin 3 → ℕ :=
  ![![7,0,0], ![0,7,0], ![0,0,7], ![4,1,2], ![2,4,1], ![1,2,4]] j

def coefficient (j : Fin 6) : ℤ := ![1, 1, 1, 7, 7, 7] j

def blockCounts (s : Fin 3) (t : Fin 6) : EntryGrid :=
  fun i j => if j = i-s then degrees t i else 0

def letterCounts (a : Fin 3 → Fin 6) : EntryGrid :=
  fun i j => ∑ s, blockCounts s (a s) i j

def signedNumerator : ℤ :=
  ∑ a : Fin 3 → Fin 6, traceWeightOnGrid 19 (letterCounts a) * ∏ i, coefficient (a i)

noncomputable section

def cyclicVar (s i : Fin 3) : Forms := X (i, i-s)

private theorem blocks_as_monomials (s : Fin 3) :
    seventhBlock (cyclicVar s 0) (cyclicVar s 1) (cyclicVar s 2) =
      ∑ t, monomial (gridCounts (blockCounts s t)) (coefficient t : ℂ) := by
  have hcounts (t : Fin 6) : gridCounts (blockCounts s t) =
      ∑ i : Fin 3, Finsupp.single (i,i-s) (degrees t i) := by
    ext k
    rcases k with ⟨i,j⟩
    simp [blockCounts, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq, eq_comm, ite_and]
  have hsplit (t : Fin 6) :
      monomial (gridCounts (blockCounts s t)) (coefficient t : ℂ) =
        C (coefficient t : ℂ) * ∏ i : Fin 3, (cyclicVar s i) ^ degrees t i := by
    simp only [hcounts, cyclicVar, X_pow_eq_monomial, ← monomial_sum_one, C_mul_monomial, mul_one]
  simp only [hsplit, Fin.prod_univ_three, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [seventhBlock, degrees, coefficient, map_ofNat]
  ring

private theorem pair_order21 :
    pair (Matrix.trace (matrix ^ 21))
      (∏ s : Fin 3, seventhBlock (cyclicVar s 0) (cyclicVar s 1) (cyclicVar s 2)) =
      (signedNumerator : ℂ) := by
  have hcounts (a : Fin 3 → Fin 6) :
      (∑ i, gridCounts (blockCounts i (a i))) = gridCounts (letterCounts a) := by
    ext k
    simp [letterCounts, Finsupp.finsetSum_apply]
  simp_rw [blocks_as_monomials]
  have h := pair_trace_prod_monomials 19
    (fun i t => gridCounts (blockCounts i t)) (fun _ t => coefficient t)
  simp only [hcounts, traceWeight_gridCounts] at h
  exact h

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem three_bias_order21 (Y : Irrep G) (hd : Y.d = 3) (hn : Fintype.card G = 21) :
    Y.bias = (signedNumerator : ℂ) / (3 * (Nat.factorial 21 : ℂ)) := by
  obtain ⟨b,L,z,hz,hM⟩ := Y.three_order21_matrix hd hn
  have hform (m : Fin 7) (s : Fin 3) :
      letterForm (LinearMap.toMatrix b b (Y.ρ (L (m,s)))) =
        (C z)^m.val * cyclicVar s 0 + (C z)^(2*m.val) * cyclicVar s 1 + (C z)^(4*m.val) * cyclicVar s 2 := by
    have hcond (i j : Fin 3) : j+s = i ↔ j = i-s := eq_sub_iff_add_eq.symm
    have h : letterForm (LinearMap.toMatrix b b (Y.ρ (L (m,s)))) =
        ∑ i : Fin 3, C (z^(m.val * 2^i.val)) * cyclicVar s i := by
      rw [letterForm, Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      simp [hM, hcond, cyclicVar, apply_ite C, ite_mul]
    rw [h, Fin.sum_univ_three]
    simp [pow_succ, Nat.mul_comm m.val, map_pow]
  have h₇ : (C z : Forms)^7 = 1 := by rw [← map_pow, hz.pow_eq_one, map_one]
  have hgeom : 1 + (C z : Forms) + (C z)^2 + (C z)^3 + (C z)^4 + (C z)^5 + (C z)^6 = 0 := by
    have h : 1+z+z^2+z^3+z^4+z^5+z^6 = 0 := by
      simpa only [sum_range_succ, sum_range_zero, pow_zero, pow_one, zero_add] using hz.geom_sum_eq_zero (by decide)
    simpa only [map_add, map_pow, map_one, map_zero] using congrArg (C : ℂ →+* Forms) h
  have hp : (∏ g : G, letterForm (LinearMap.toMatrix b b (Y.ρ g))) =
      ∏ s : Fin 3, seventhBlock (cyclicVar s 0) (cyclicVar s 1) (cyclicVar s 2) := by
    rw [← L.prod_comp (fun g => letterForm (LinearMap.toMatrix b b (Y.ρ g))),
      Fintype.prod_prod_type, prod_comm]
    simp_rw [hform, product_seventh_weights _ _ _ _ h₇ hgeom]
  rw [Y.bias_eq_pair b, hd, hn, hp]
  change pair (Matrix.trace (matrix ^ 21)) _ / _ = _
  rw [pair_order21]
  norm_num

end

set_option maxRecDepth 16384 in
theorem signedNumerator_value : signedNumerator = 6205223962828800 := by decide +kernel

noncomputable section

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem three_load_order21 (Y : Irrep G) (hd : Y.d = 3) (hn : Fintype.card G = 21) : load Y < 1 := by
  have h0 : 0 ≤ load Y := mul_nonneg (scale_pos _).le (norm_nonneg _)
  apply (pow_lt_pow_iff_left₀ h0 zero_le_one (by decide : (8 : ℕ) ≠ 0)).mp
  rw [load, mul_pow, scale_pow, hn, three_bias_order21 Y hd hn, signedNumerator_value,
    norm_div, norm_mul, Complex.norm_intCast, Complex.norm_ofNat, Complex.norm_natCast]
  norm_num [Nat.factorial_succ]

end
end Order21
end TP144.Rot

#print axioms TP144.Rot.Order21.three_bias_order21
#print axioms TP144.Rot.Order21.signedNumerator_value
#print axioms TP144.Rot.Order21.three_load_order21
