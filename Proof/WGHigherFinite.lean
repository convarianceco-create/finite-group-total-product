module

public import Proof.WGHigherBiasBound
public import Proof.WGThreeLoad
public import Proof.NoTetra
public import Proof.DegreeDvd

@[expose] public section

/-! Rational checks of the all-degree finite bound at exceptional orders. -/

noncomputable section
open Finset

namespace TotalProduct.Irrep

def realCombinedWeight (r m j : ℕ) : ℝ := ((r+1 : ℝ) - j) * (-1)^j * ((m-j+r).choose r)

theorem ofReal_combinedWeight (r m j : ℕ) : (realCombinedWeight r m j : ℂ) =
    DirectionMoments.combinedWeight r m j := by
  simp [realCombinedWeight, DirectionMoments.combinedWeight]

def realAppendixNorm (r m : ℕ) : ℝ :=
  (∑ j : Fin (r+1), (realCombinedWeight r m j.val + realCombinedWeight r m (j.val+1))^2) +
    ∑ j : Fin r, ((j.val : ℝ) / ((r-j.val : ℕ) : ℝ)) * (realCombinedWeight r m (j.val+1))^2

theorem appendixNorm_real (r m : ℕ) : appendixNorm r m = realAppendixNorm r m := by
  simp only [appendixNorm, realAppendixNorm, ← ofReal_combinedWeight, ← Complex.ofReal_add,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

def appendixBiasSquare (n r f : ℕ) : ℝ :=
  let m := n-f
  ((n : ℝ)/(r+1))^r * realAppendixNorm r m * (((n : ℝ)/(r+1)-f)/m)^(m-r) /
    ((m.descFactorial r : ℝ) * (r+1)^2)

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (Y : Irrep G)

theorem bias_sq_le_appendix {r : ℕ} (hd : Y.d = r+1) (F : Finset G)
    (hf : ∀ g ∈ F, ∃ z : ℂ, Y.ρ g = z • (1 : Module.End ℂ Y.V)) (hr : r ≤ Fᶜ.card) :
    ‖Y.bias‖^2 ≤ appendixBiasSquare (Fintype.card G) r F.card := by
  have h := Y.higher_bias_bound hd F hf hr
  dsimp only at h
  have hdesc : (0 : ℝ) < Fᶜ.card.descFactorial r := by exact_mod_cast Nat.descFactorial_pos.mpr hr
  unfold appendixBiasSquare
  rw [← card_compl F, le_div_iff₀ (mul_pos hdesc (by positivity))]
  rw [hd, Nat.cast_succ, appendixNorm_real, mul_pow] at h
  convert h using 1
  ring

theorem load_pow_le_appendix {r : ℕ} (hd : Y.d = r+1) (F : Finset G)
    (hf : ∀ g ∈ F, ∃ z : ℂ, Y.ρ g = z • (1 : Module.End ℂ Y.V)) (hr : r ≤ Fᶜ.card) :
    load Y ^ 8 ≤ (3 : ℝ)^(3*Fintype.card G) * (appendixBiasSquare (Fintype.card G) r F.card)^4 := by
  rw [load, mul_pow, scale_pow, show (8 : ℕ) = 2*4 by rfl, pow_mul ‖Y.bias‖ 2 4]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) (Y.bias_sq_le_appendix hd F hf hr) 4) (by positivity)

private theorem load_lt_of_rational_check {r n : ℕ} (hd : Y.d = r+1) (hn : Fintype.card G = n)
    (hr : r+1 ≤ n) (t : ℝ) (ht : 0 ≤ t) (hc : (3 : ℝ)^(3*n) * (appendixBiasSquare n r 1)^4 < t^8) :
    load Y < t := by
  have h := Y.load_pow_le_appendix hd {1} (by intro g hg; rw [mem_singleton.mp hg]; exact ⟨1, by simp⟩)
    (by rw [card_compl, card_singleton, hn]; omega)
  rw [hn, card_singleton] at h
  exact (pow_lt_pow_iff_left₀ (mul_nonneg (scale_pos _).le (norm_nonneg _)) ht (by decide : (8 : ℕ) ≠ 0)).mp
    (h.trans_lt hc)

set_option maxRecDepth 4096 in
theorem load_degree4_order20 (hd : Y.d = 4) (hn : Fintype.card G = 20) : load Y < 2234/1000 := by
  apply Y.load_lt_of_rational_check hd hn (by decide) _ (by norm_num)
  norm_num [appendixBiasSquare, realAppendixNorm, realCombinedWeight, Fin.sum_univ_succ,
    Nat.cast_choose_two, Nat.choose, Nat.descFactorial_succ]

set_option maxRecDepth 4096 in
theorem load_degree4_order48 (hd : Y.d = 4) (hn : Fintype.card G = 48) : load Y < 75/100 := by
  apply Y.load_lt_of_rational_check hd hn (by decide) _ (by norm_num)
  norm_num [appendixBiasSquare, realAppendixNorm, realCombinedWeight, Fin.sum_univ_succ,
    Nat.cast_choose_two, Nat.choose, Nat.descFactorial_succ]

set_option maxRecDepth 4096 in
theorem load_degree6_order48 (hd : Y.d = 6) (hn : Fintype.card G = 48) : load Y < 75/100 := by
  apply Y.load_lt_of_rational_check hd hn (by decide) _ (by norm_num)
  norm_num [appendixBiasSquare, realAppendixNorm, realCombinedWeight, Fin.sum_univ_succ,
    Nat.cast_choose_two, Nat.choose, Nat.descFactorial_succ]

set_option maxRecDepth 4096 in
theorem load_degree4_order24_or_28 (hd : Y.d = 4)
    (hn : Fintype.card G = 24 ∨ Fintype.card G = 28) : load Y < 2005/1000 := by
  rcases hn with h | h
  all_goals
    apply Y.load_lt_of_rational_check hd h (by decide) _ (by norm_num)
    norm_num [appendixBiasSquare, realAppendixNorm, realCombinedWeight, Fin.sum_univ_succ,
      Nat.choose, Nat.descFactorial_succ]

set_option maxRecDepth 4096 in
theorem load_degree5_order30 (hd : Y.d = 5) (hn : Fintype.card G = 30) : load Y < 2005/1000 := by
  apply Y.load_lt_of_rational_check hd hn (by decide) _ (by norm_num)
  norm_num [appendixBiasSquare, realAppendixNorm, realCombinedWeight, Fin.sum_univ_succ,
    Nat.choose, Nat.descFactorial_succ]

/-- The complete `high48` field of the reduction. -/
theorem load_at_48 (hn : Fintype.card G = 48) (hd : 3 ≤ Y.d) : load Y ≤ 75/100 := by
  obtain ⟨ι, inst, R, hsum, hreg⟩ := regular_decomp G
  have hw := OrdinaryEstimates.weight_lower R hreg Y
  have h₁ := OrdinaryEstimates.one_weight R hreg
  have hpair := OrdinaryEstimates.weight_pair R hsum Y.d (by omega)
  have hs : Y.d^2 < 48 := by omega
  have hub : Y.d ≤ 6 := by
    by_contra! h
    have hp := Nat.pow_le_pow_left (show 7 ≤ Y.d by omega) 2
    norm_num at hp
    omega
  have hne : Y.d ≠ 5 := by
    intro h
    have hv := Y.degree_dvd
    rw [h, hn] at hv
    norm_num at hv
  have hc : Y.d = 3 ∨ Y.d = 4 ∨ Y.d = 6 := by omega
  rcases hc with h | h | h
  · linarith [Y.three_load48 h hn]
  · exact (Y.load_degree4_order48 h hn).le
  · exact (Y.load_degree6_order48 h hn).le

end TotalProduct.Irrep

#print axioms TotalProduct.Irrep.load_degree4_order20
#print axioms TotalProduct.Irrep.load_at_48
