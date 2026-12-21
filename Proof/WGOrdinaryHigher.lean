module

public import Proof.WGHigherTail

@[expose] public section

/-! The ordinary estimates in degrees at least four, and the remaining
degree-three estimates whenever three scalar letters are available. -/

noncomputable section
open Finset
namespace TotalProduct.Irrep

open Fock.Three

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (Y : Irrep G)

theorem higher_load_ordinary (hd : 4 ≤ Y.d)
    (h20 : Fintype.card G = 20 → Y.d ≠ 4) : load Y ≤ 2005/1000 := by
  let n := Fintype.card G
  by_cases hn : 32 ≤ n
  · exact (Y.higher_load_from32 hd hn).le
  have hsize := Y.degree_mul_succ_le_card (by omega)
  change Y.d * (Y.d+1) ≤ n at hsize
  have hd5 : Y.d ≤ 5 := by
    by_contra! hh
    have h := Nat.mul_le_mul (show 6 ≤ Y.d by omega) (show 7 ≤ Y.d+1 by omega)
    omega
  have hv := Y.degree_dvd
  change Y.d ∣ n at hv
  by_cases h4 : Y.d = 4
  · rw [h4] at hv hsize
    norm_num at hsize
    have hne : n ≠ 20 := fun he => h20 he h4
    have h : n = 24 ∨ n = 28 := by omega
    exact (Y.load_degree4_order24_or_28 h4 h).le
  · have h5 : Y.d = 5 := by omega
    rw [h5] at hv hsize
    norm_num at hsize
    exact (Y.load_degree5_order30 h5 (by omega)).le

set_option maxRecDepth 4096 in
private theorem three_scalar_small_check (n : ℕ) (hlo : 12 ≤ n) (hhi : n < 36)
    (hd : 3 ∣ n) : (3 : ℝ)^(3*n) * (threeBiasSquare n 3)^4 < (2005/1000 : ℝ)^8 := by
  interval_cases n <;> norm_num at hd
  all_goals norm_num [threeBiasSquare, weight, threeMinorC1, threeMinorC2,
    Nat.cast_choose_two, Nat.descFactorial_succ]

theorem three_load_with_three_scalars (hd : Y.d = 3) (hne : Fintype.card G ≠ 36)
    (F : Finset G) (hf : F.card = 3)
    (hs : ∀ g ∈ F, ∃ z : ℂ, Y.ρ g = z • (1 : Module.End ℂ Y.V)) :
    load Y < 2005/1000 := by
  by_cases hh : 39 ≤ Fintype.card G
  · linarith [Y.three_load_from39 hd hh]
  have hsize := Y.degree_mul_succ_le_card (by omega)
  have hv : 3 ∣ Fintype.card G := hd ▸ Y.degree_dvd
  rw [hd] at hsize
  norm_num at hsize
  have h := Y.three_load_pow_le hd F hs (by rw [card_compl, hf]; omega)
  rw [hf] at h
  have h0 : 0 ≤ load Y := mul_nonneg (scale_pos _).le (norm_nonneg _)
  apply (pow_lt_pow_iff_left₀ h0 (by norm_num : (0 : ℝ) ≤ 2005/1000)
    (by decide : (8 : ℕ) ≠ 0)).mp
  exact h.trans_lt (three_scalar_small_check _ hsize (by omega) hv)

end TotalProduct.Irrep

#print axioms TotalProduct.Irrep.higher_load_ordinary
#print axioms TotalProduct.Irrep.three_load_with_three_scalars
