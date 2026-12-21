module

public import Proof.WGHigherEnvelope

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Rational tail comparisons after reducing to the degree-four envelope. -/

noncomputable section
open Finset

namespace TotalProduct.Irrep

private theorem fourEnvelope_le (n : ℕ) (hn : 32 ≤ n) :
    higherEnvelope n 3 ≤ (n+3 : ℝ)^6 / (8 * (4 : ℝ)^n) := by
  have hn' : (32 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have h1 : (0 : ℝ) < (n : ℝ)-1 := by linarith
  have h2 : (0 : ℝ) < (n : ℝ)-2 := by linarith
  have hdesc : (n.descFactorial 3 : ℝ) = (n : ℝ)*((n : ℝ)-1)*((n : ℝ)-2) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.cast_mul, Nat.cast_one,
      Nat.sub_zero, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
      Nat.cast_ofNat]
    ring
  have hchoose : ((n+3).choose 3 : ℝ) ≤ (n+3 : ℝ)^3/6 := by
    simpa [Nat.factorial] using (Nat.choose_le_pow_div (α := ℝ) 3 (n+3))
  have hratio : (n : ℝ)^2 / (((n : ℝ)-1)*((n : ℝ)-2)) ≤ 9/8 := by
    rw [div_le_iff₀ (mul_pos h1 h2)]
    have h := mul_le_mul (show (31/32 : ℝ)*n ≤ (n : ℝ)-1 by linarith)
      (show (30/32 : ℝ)*n ≤ (n : ℝ)-2 by linarith)
      (show 0 ≤ (30/32 : ℝ)*n by positivity) h1.le
    linarith [sq_nonneg (n : ℝ)]
  have hcancel : (n : ℝ)^3 / (n.descFactorial 3 : ℝ) =
      (n : ℝ)^2 / (((n : ℝ)-1)*((n : ℝ)-2)) := by
    rw [hdesc]
    field_simp
  calc
    higherEnvelope n 3 = (4 * (((n+3).choose 3 : ℝ)^2) *
      ((n : ℝ)^3 / (n.descFactorial 3 : ℝ))) / (4 : ℝ)^n := by
        unfold higherEnvelope
        norm_num [div_eq_mul_inv, mul_inv_rev]
        ring
    _ ≤ (4 * (((n+3 : ℝ)^3 / 6)^2) * (9/8)) / (4 : ℝ)^n := by
      rw [hcancel]
      gcongr
    _ = _ := by ring

private def fourTail (n : ℕ) : ℝ := (n+3 : ℝ)^24 * (27/256 : ℝ)^n / (8 : ℝ)^4

private theorem tail_power_antitone (p : ℕ) (hp : p ≤ 8) :
    AntitoneOn (fun n : ℕ => (n : ℝ)^p * fourTail n) (Set.Ici 32) := by
  apply antitoneOn_nat_Ici_of_succ_le
  intro n hn
  have hn' : (32 : ℝ) ≤ n := by exact_mod_cast hn
  let a : ℝ := 33/32
  have ha : 1 ≤ a := by norm_num [a]
  have h₁ : (n+1 : ℝ) ≤ a*n := by dsimp [a]; linarith
  have h₂ : (n+1+3 : ℝ) ≤ a*(n+3) := by dsimp [a]; linarith
  have hnum : a^(p+24) * (27/256 : ℝ) ≤ 1 := by
    calc
      _ ≤ a^32 * (27/256 : ℝ) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (by omega)) (by positivity)
      _ ≤ _ := by norm_num [a]
  simp only [fourTail, Nat.cast_succ]
  calc
    _ ≤ (a*(n : ℝ))^p * ((a*(n+3 : ℝ))^24 * (27/256 : ℝ)^(n+1) / (8 : ℝ)^4) := by
      gcongr
    _ = (a^(p+24) * (27/256 : ℝ)) * ((n : ℝ)^p * ((n+3 : ℝ)^24 * (27/256 : ℝ)^n / (8 : ℝ)^4)) := by
      rw [mul_pow, mul_pow, pow_add a, pow_succ (27/256 : ℝ)]
      ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hnum

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (Y : Irrep G)

theorem degree_mul_succ_le_card (hd : 2 ≤ Y.d) :
    Y.d * (Y.d+1) ≤ Fintype.card G := by
  obtain ⟨ι, inst, R, hsum, hreg⟩ := regular_decomp G
  have hw := OrdinaryEstimates.weight_lower R hreg Y
  have h₁ := OrdinaryEstimates.one_weight R hreg
  have hpair := OrdinaryEstimates.weight_pair R hsum Y.d (by omega)
  have hs : Y.d^2 < Fintype.card G := by omega
  obtain ⟨k, hk⟩ := Y.degree_dvd
  rw [hk] at hs ⊢
  rw [pow_two] at hs
  exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left hs))

private theorem load_pow_le_fourTail (hd : 4 ≤ Y.d) (hn : 32 ≤ Fintype.card G) :
    load Y ^ 8 ≤ fourTail (Fintype.card G) := by
  let n := Fintype.card G
  let r := Y.d-1
  have hd' : Y.d = r+1 := by dsimp [r]; omega
  have hr : 3 ≤ r := by dsimp [r]; omega
  have hn' : (r+1)*(r+2) ≤ n := by
    have h := Y.degree_mul_succ_le_card (by omega)
    rw [hd'] at h
    exact h
  have hrn : r ≤ n := by
    exact (show r ≤ r+1 by omega).trans
      ((Nat.le_mul_of_pos_right (r+1) (by omega : 0 < r+2)).trans hn')
  have h := ((Y.bias_sq_le_higherEnvelope hd' hr hrn).trans
    (higherEnvelope_le_four n r hr hn')).trans (fourEnvelope_le n hn)
  rw [load, mul_pow, scale_pow, show (8 : ℕ) = 2*4 by rfl, pow_mul ‖Y.bias‖ 2 4]
  calc
    _ ≤ (3 : ℝ)^(3*n) * (((n+3 : ℝ)^6 / (8 * (4 : ℝ)^n))^4) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h _) (by positivity)
    _ = fourTail n := by
      have h₃ : (3 : ℝ)^(3*n) = (27 : ℝ)^n := by rw [pow_mul]; norm_num
      have h₄ : ((4 : ℝ)^n)^4 = (256 : ℝ)^n := by
        rw [← pow_mul, mul_comm n, pow_mul]; norm_num
      rw [fourTail, h₃, div_pow, mul_pow, h₄, ← pow_mul, div_pow]
      norm_num
      ring

set_option maxRecDepth 4096 in
theorem higher_load_from32 (hd : 4 ≤ Y.d) (hn : 32 ≤ Fintype.card G) :
    load Y < 2005/1000 := by
  have hbase : (32 : ℕ) ∈ Set.Ici 32 := Set.mem_Ici.mpr (Nat.le_refl 32)
  have hmono := tail_power_antitone 0 (by decide) hbase (Set.mem_Ici.mpr hn) hn
  simp only [pow_zero, one_mul] at hmono
  have h0 : 0 ≤ load Y := mul_nonneg (scale_pos _).le (norm_nonneg _)
  apply (pow_lt_pow_iff_left₀ h0 (by norm_num : (0 : ℝ) ≤ 2005/1000) (by decide : (8 : ℕ) ≠ 0)).mp
  exact ((Y.load_pow_le_fourTail hd hn).trans hmono).trans_lt (by norm_num [fourTail])

set_option maxRecDepth 4096 in
theorem higher_load_order36 (hd : 4 ≤ Y.d) (hn : Fintype.card G = 36) :
    load Y < 1710/1000 := by
  have h := Y.load_pow_le_fourTail hd (by omega)
  rw [hn] at h
  have h0 : 0 ≤ load Y := mul_nonneg (scale_pos _).le (norm_nonneg _)
  apply (pow_lt_pow_iff_left₀ h0 (by norm_num : (0 : ℝ) ≤ 1710/1000) (by decide : (8 : ℕ) ≠ 0)).mp
  exact h.trans_lt (by norm_num [fourTail])

set_option maxRecDepth 4096 in
theorem load_large (hd : 3 ≤ Y.d) (hn : 72 ≤ Fintype.card G) :
    load Y < 9 / (2 * Fintype.card G) := by
  by_cases h3 : Y.d = 3
  · exact Y.three_load_large h3 hn
  have h := Y.load_pow_le_fourTail (by omega) (by omega)
  have hmono := tail_power_antitone 8 (by decide) (show 72 ∈ Set.Ici 32 by decide)
    (Set.mem_Ici.mpr (show 32 ≤ Fintype.card G by omega)) hn
  have h' : ((Fintype.card G : ℝ) * load Y)^8 < (9/2 : ℝ)^8 := by
    rw [mul_pow]
    exact ((mul_le_mul_of_nonneg_left h (by positivity)).trans hmono).trans_lt (by norm_num [fourTail])
  have hn' : (0 : ℝ) < Fintype.card G := by positivity
  have h0 : 0 ≤ load Y := mul_nonneg (scale_pos _).le (norm_nonneg _)
  have hh := (pow_lt_pow_iff_left₀ (mul_nonneg hn'.le h0) (by norm_num : (0 : ℝ) ≤ 9/2)
    (by decide : (8 : ℕ) ≠ 0)).mp h'
  exact (lt_div_iff₀ (mul_pos (by norm_num) hn')).mpr (by linarith)

end TotalProduct.Irrep

#print axioms TotalProduct.Irrep.higher_load_from32
#print axioms TotalProduct.Irrep.higher_load_order36
#print axioms TotalProduct.Irrep.load_large
