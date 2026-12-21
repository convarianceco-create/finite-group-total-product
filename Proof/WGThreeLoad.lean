module

public import Proof.WGThreeBias
public import Proof.Upper

@[expose] public section

/-! Rational certificates for the degree-three Appendix C estimates. -/

noncomputable section
namespace TotalProduct.Irrep

open Finset Fock.Three

def threeBiasSquare (n f : ℕ) : ℝ :=
  let m := n - f
  ((m+2).choose 2 : ℝ)^2 * ((n : ℝ) / 3)^2 * weight (threeMinorC1 m) (threeMinorC2 m) *
    (((n : ℝ) / 3 - f) / m) ^ (m - 2) / m.descFactorial 2

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (X : Irrep G)

theorem three_bias_sq_le (hd : X.d = 3) (F : Finset G)
    (hf : ∀ g ∈ F, ∃ z : ℂ, X.ρ g = z • (1 : Module.End ℂ X.V)) (hm : 2 ≤ Fᶜ.card) :
    ‖X.bias‖^2 ≤ threeBiasSquare (Fintype.card G) F.card := by
  have h := X.three_bias_bound hd F hf hm
  dsimp only at h
  let m := Fᶜ.card
  have hdesc : (0 : ℝ) < m.descFactorial 2 := by exact_mod_cast Nat.descFactorial_pos.mpr hm
  have hc : (0 : ℝ) < ((m+2).choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ m+2)
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hc 2)] at h
  unfold threeBiasSquare
  rw [← card_compl F, le_div_iff₀ hdesc]
  convert h using 1 <;> ring

theorem three_load_pow_le (hd : X.d = 3) (F : Finset G)
    (hf : ∀ g ∈ F, ∃ z : ℂ, X.ρ g = z • (1 : Module.End ℂ X.V)) (hm : 2 ≤ Fᶜ.card) :
    load X ^ 8 ≤ (3 : ℝ)^(3 * Fintype.card G) * (threeBiasSquare (Fintype.card G) F.card)^4 := by
  rw [load, mul_pow, scale_pow, show (8 : ℕ) = 2*4 by rfl, pow_mul ‖X.bias‖ 2 4]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) (X.three_bias_sq_le hd F hf hm) 4)
    (by positivity)

theorem three_load_identity_pow_le (hd : X.d = 3) (hn : 3 ≤ Fintype.card G) :
    load X ^ 8 ≤ (3 : ℝ)^(3 * Fintype.card G) * (threeBiasSquare (Fintype.card G) 1)^4 := by
  have h := X.three_load_pow_le hd {1} (by intro g hg; rw [mem_singleton.mp hg]; exact ⟨1, by simp⟩)
    (by rw [card_compl, card_singleton]; omega)
  simpa only [card_singleton] using h

private theorem three_load_lt_of_check (hd : X.d = 3) (n : ℕ) (hn : Fintype.card G = n)
    (h₀ : 3 ≤ n) (t : ℝ) (ht : 0 ≤ t) (h : (3 : ℝ)^(3*n) * (threeBiasSquare n 1)^4 < t^8) :
    load X < t := by
  have hX : 0 ≤ load X := mul_nonneg (scale_pos _).le (norm_nonneg _)
  apply (pow_lt_pow_iff_left₀ hX ht (by decide : (8 : ℕ) ≠ 0)).mp
  have hb := X.three_load_identity_pow_le hd (hn ▸ h₀)
  rw [hn] at hb
  exact hb.trans_lt h

theorem three_load36 (hd : X.d = 3) (hn : Fintype.card G = 36) : load X < 2118/1000 := by
  apply X.three_load_lt_of_check hd 36 hn (by decide) _ (by norm_num)
  norm_num [threeBiasSquare, weight, threeMinorC1, threeMinorC2, Nat.cast_choose_two, Nat.descFactorial_succ]

theorem three_load48 (hd : X.d = 3) (hn : Fintype.card G = 48) : load X < 710/1000 := by
  apply X.three_load_lt_of_check hd 48 hn (by decide) _ (by norm_num)
  norm_num [threeBiasSquare, weight, threeMinorC1, threeMinorC2, Nat.cast_choose_two, Nat.descFactorial_succ]

end TotalProduct.Irrep

#print axioms TotalProduct.Irrep.three_load36
#print axioms TotalProduct.Irrep.three_load48
