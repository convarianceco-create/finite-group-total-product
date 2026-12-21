module

public import Proof.WGThreeLoad
public import Proof.DegreeDvd
public import Mathlib.Tactic.IntervalCases

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The degree-three part of the large-order field of `Estimates`. -/

noncomputable section
namespace TotalProduct.Irrep

open Finset Fock.Three

private theorem threeWeight_le (m : ℕ) (hm : 4 ≤ m) :
    weight (threeMinorC1 m) (threeMinorC2 m) ≤ 4 / 9 := by
  let x : ℝ := m
  have hx : 4 ≤ x := by change (4 : ℝ) ≤ (m : ℝ); exact_mod_cast hm
  change weight ((2/3) * x / (x+2)) ((1/3) * x * (x-1) / ((x+2)*(x+1))) ≤ _
  have hp : 0 < 9 * (x+2)^2 * (x+1)^2 := by positivity
  have he : weight ((2/3) * x / (x+2)) ((1/3) * x * (x-1) / ((x+2)*(x+1))) =
      (4*x^4 + 16*x^3 + 72*x^2 + 84*x + 36) / (9 * (x+2)^2 * (x+1)^2) := by
    unfold weight
    field_simp (disch := positivity)
    ring
  rw [he, div_le_iff₀ hp]
  have hsub : 0 ≤ x - 4 := sub_nonneg.mpr hx
  have hg : 0 ≤ (x-4) * (8*(x-4)^2+76*(x-4)+188) + 28 := by positivity
  nlinarith only [hg]

private theorem deleted_factor_le (m : ℕ) (hm : 38 ≤ m) :
    (1 - 2 / (m : ℝ))^(m-2) ≤ 152/1000 := by
  have hm' : (38 : ℝ) ≤ m := by exact_mod_cast hm
  have hmp : (0 : ℝ) < m := by linarith
  have hnn : 0 ≤ 1 - 2 / (m : ℝ) := sub_nonneg.mpr ((div_le_iff₀ hmp).mpr (by linarith))
  have hn : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_ofNat]
  have hx : ((m - 2 : ℕ) : ℝ) * (-(2 / (m : ℝ))) ≤ -(189/100 : ℝ) := by
    rw [hn, ← neg_div, ← mul_div_assoc, div_le_iff₀ hmp]
    linarith
  calc
    _ ≤ Real.exp (-(2 / (m : ℝ)))^(m-2) :=
      pow_le_pow_left₀ hnn (Real.one_sub_le_exp_neg _) _
    _ ≤ Real.exp (-(189/100 : ℝ)) := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr hx
    _ ≤ _ := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num : 0 < (152/1000 : ℝ))]
      exact le_trans (by norm_num [Finset.sum_range_succ] : (152/1000 : ℝ)⁻¹ ≤
        ∑ j ∈ range 8, (189/100 : ℝ)^j / j.factorial)
        (Real.sum_le_exp_of_nonneg (by norm_num) 8)

private theorem square_normalized (n : ℕ) (hn : 3 ≤ n) :
    let m := n - 1
    (3 : ℝ)^n * threeBiasSquare n 1 =
      ((n+1).choose 2 : ℝ)^2 * (3 * (n : ℝ)^2 / ((m : ℝ) * ((m : ℝ)-1))) *
        weight (threeMinorC1 m) (threeMinorC2 m) * (1 - 2 / (m : ℝ))^(m-2) := by
  intro m
  have hm : 2 ≤ m := by omega
  have hnm : (n : ℝ) = (m : ℝ) + 1 := by exact_mod_cast (show n = m + 1 by omega)
  have hd : (m.descFactorial 2 : ℝ) = (m : ℝ) * ((m : ℝ)-1) := Nat.cast_descFactorial_two ℝ m
  have hb : ((n : ℝ)/3 - 1) / m = (1 - 2 / (m : ℝ))/3 := by
    rw [hnm]
    field_simp (disch := positivity)
    ring
  have hp : (3 : ℝ)^n = (3 : ℝ)^(m-2)*27 := by
    conv_lhs => rw [show n = (m-2)+3 by omega, pow_add]
    norm_num
  unfold threeBiasSquare
  simp only [Nat.cast_one]
  change (3 : ℝ)^n * (((m+2).choose 2 : ℝ)^2 * ((n : ℝ) / 3)^2 *
    weight (threeMinorC1 m) (threeMinorC2 m) * (((n : ℝ)/3 - 1) / m)^(m-2) / m.descFactorial 2) = _
  rw [show m+2 = n+1 by omega, hp, hd, hb, div_pow (1 - 2 / (m : ℝ)) 3 (m-2)]
  field_simp (disch := positivity)
  ring

private theorem normalized_le (n : ℕ) (hn : 72 ≤ n) :
    (3 : ℝ)^n * threeBiasSquare n 1 ≤ (215/1000) * ((n+1).choose 2 : ℝ)^2 := by
  let m := n - 1
  have hn' : (72 : ℝ) ≤ n := by exact_mod_cast hn
  have hnm : (m : ℝ) = (n : ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hmpos : (0 : ℝ) < m := by rw [hnm]; linarith
  have hm1pos : (0 : ℝ) < (m : ℝ)-1 := by rw [hnm]; linarith
  have hratio : 3 * (n : ℝ)^2 / ((m : ℝ) * ((m : ℝ)-1)) ≤ 3 * (106/100) := by
    rw [div_le_iff₀ (mul_pos hmpos hm1pos), hnm]
    have hp := mul_nonneg (by linarith : 0 ≤ (n : ℝ)-72) (by linarith : 0 ≤ (n : ℝ)-72)
    nlinarith only [hn', hp]
  rw [square_normalized n (by omega)]
  change ((n+1).choose 2 : ℝ)^2 * (3 * (n : ℝ)^2 / ((m : ℝ) * ((m : ℝ)-1))) *
    weight (threeMinorC1 m) (threeMinorC2 m) * (1 - 2 / (m : ℝ))^(m-2) ≤ _
  have hw : 0 ≤ weight (threeMinorC1 m) (threeMinorC2 m) := by unfold weight; positivity
  have hd : 0 ≤ (1 - 2 / (m : ℝ))^(m-2) := by
    apply pow_nonneg
    apply sub_nonneg.mpr
    rw [div_le_iff₀ hmpos, hnm]
    linarith
  calc
    _ ≤ ((n+1).choose 2 : ℝ)^2 * (3 * (106/100)) * (4/9) * (152/1000) := by
      exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hratio (sq_nonneg _)) (threeWeight_le m (by omega)) hw
          (by positivity)) (deleted_factor_le m (by omega)) hd (by positivity)
    _ ≤ _ := by nlinarith only [sq_nonneg ((n+1).choose 2 : ℝ)]

private def tailEnvelope (n : ℕ) : ℝ := ((n : ℝ) * ((n+1).choose 2 : ℝ))^8 / (3 : ℝ)^n

private theorem tail_antitone : AntitoneOn tailEnvelope (Set.Ici 72) := by
  apply antitoneOn_nat_Ici_of_succ_le
  intro n hn
  have hn' : (72 : ℝ) ≤ n := by exact_mod_cast hn
  let a : ℝ := (n : ℝ) * ((n+1).choose 2 : ℝ)
  let b : ℝ := (n+1 : ℝ) * ((n+2).choose 2 : ℝ)
  have hs : b ≤ (9/8) * a := by
    have hp : ((n : ℝ)+1)*((n : ℝ)+2) ≤ (9/8) * (n : ℝ)^2 := by
      nlinarith only [hn', sq_nonneg ((n : ℝ)-72)]
    have hc := mul_le_mul_of_nonneg_right hp (show 0 ≤ ((n : ℝ)+1)/2 by positivity)
    dsimp only [a, b]
    simp only [Nat.cast_choose_two, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    linarith only [hc]
  have hb : b^8 ≤ 3*a^8 := by
    calc
      _ ≤ ((9/8)*a)^8 := pow_le_pow_left₀ (by positivity) hs _
      _ ≤ _ := by rw [mul_pow]; gcongr; norm_num
  unfold tailEnvelope
  rw [pow_succ, Nat.cast_succ]
  change b^8 / ((3 : ℝ)^n * 3) ≤ a^8 / (3 : ℝ)^n
  rw [mul_comm ((3 : ℝ)^n) 3, ← div_div, div_le_div_iff_of_pos_right (by positivity),
    div_le_iff₀ (by norm_num : (0:ℝ) < 3)]
  simpa only [mul_comm] using hb

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (X : Irrep G)

private theorem three_load_from (hd : X.d = 3) (n₀ : ℕ) (hn₀ : 72 ≤ n₀)
    (hnG : n₀ ≤ Fintype.card G) (t : ℝ) (ht₀ : 0 ≤ t)
    (hbase : (215/1000)^4 * tailEnvelope n₀ < t^8) :
    load X < t / Fintype.card G := by
  let n := Fintype.card G
  have hn : 72 ≤ n := hn₀.trans hnG
  have hb := X.three_load_identity_pow_le hd (by omega)
  change load X ^ 8 ≤ (3 : ℝ)^(3*n) * (threeBiasSquare n 1)^4 at hb
  have hnormalized := normalized_le n hn
  have hnpos : (0 : ℝ) < n := by positivity
  have hp : 0 ≤ threeBiasSquare n 1 := by
    simpa only [Finset.card_singleton] using (sq_nonneg ‖X.bias‖).trans
      (X.three_bias_sq_le hd {1} (by intro g hg; rw [Finset.mem_singleton.mp hg]; exact ⟨1, by simp⟩)
        (by rw [Finset.card_compl, Finset.card_singleton]; omega))
  have hpow := pow_le_pow_left₀ (mul_nonneg (by positivity) hp) hnormalized 4
  have ht : ((n : ℝ) * load X)^8 ≤ (215/1000)^4 * tailEnvelope n := by
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_left hb (by positivity)).trans
    have hpos : 0 < (3 : ℝ)^n := by positivity
    unfold tailEnvelope
    rw [← mul_div_assoc, le_div_iff₀ hpos]
    have h₃ : (3 : ℝ)^(3*n) * (3 : ℝ)^n = ((3 : ℝ)^n)^4 := by rw [← pow_add, ← pow_mul]; congr 1; omega
    calc
      _ = (n : ℝ)^8 * ((3 : ℝ)^n * threeBiasSquare n 1)^4 := by rw [mul_pow, ← h₃]; ring
      _ ≤ (n : ℝ)^8 * ((215/1000) * ((n+1).choose 2 : ℝ)^2)^4 :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by rw [mul_pow, ← pow_mul (↑((n+1).choose 2) : ℝ) 2 4, mul_pow]; ring
  have hend : ((n : ℝ) * load X)^8 < t^8 :=
    ht.trans_lt ((mul_le_mul_of_nonneg_left (tail_antitone (Set.mem_Ici.mpr hn₀) (Set.mem_Ici.mpr hn) hnG)
      (by norm_num : 0 ≤ (215/1000 : ℝ)^4)).trans_lt hbase)
  have hX : 0 ≤ load X := mul_nonneg (scale_pos _).le (norm_nonneg _)
  have hm := (pow_lt_pow_iff_left₀ (mul_nonneg hnpos.le hX) ht₀ (by decide : (8 : ℕ) ≠ 0)).mp hend
  exact (lt_div_iff₀ hnpos).mpr (by simpa only [mul_comm] using hm)

set_option maxRecDepth 4096 in
theorem three_load_large (hd : X.d = 3) (hn : 72 ≤ Fintype.card G) :
    load X < 9 / (2 * Fintype.card G) := by
  calc
    _ < (9/2 : ℝ) / Fintype.card G := X.three_load_from hd 72 (by decide) hn _ (by norm_num)
      (by norm_num [tailEnvelope, Nat.cast_choose_two])
    _ = _ := by ring

set_option maxRecDepth 4096 in
/-- From order 168, the general degree-three bound is below the rotation cap. -/
theorem three_load_rotation_tail (hd : X.d = 3) (hn : 168 ≤ Fintype.card G) :
    load X < 2/1000000 := by
  calc
    _ < (168/500000 : ℝ) / Fintype.card G := X.three_load_from hd 168 (by decide) hn _ (by norm_num)
      (by norm_num [tailEnvelope, Nat.cast_choose_two])
    _ ≤ _ := by
      have h : (168 : ℝ) ≤ Fintype.card G := by exact_mod_cast hn
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card G)]
      linarith

set_option maxRecDepth 4096 in
private theorem check_39_to_71 (n : ℕ) (hlo : 39 ≤ n) (hhi : n < 72) (hdvd : 3 ∣ n) :
    (3 : ℝ)^(3*n) * (threeBiasSquare n 1)^4 < (17/10 : ℝ)^8 := by
  interval_cases n <;> norm_num at hdvd
  all_goals norm_num [threeBiasSquare, weight, threeMinorC1, threeMinorC2, Nat.cast_choose_two, Nat.descFactorial_succ]

theorem three_load_from39 (hd : X.d = 3) (hn : 39 ≤ Fintype.card G) : load X < 17/10 := by
  by_cases h : 72 ≤ Fintype.card G
  · have hn' : (72 : ℝ) ≤ Fintype.card G := by exact_mod_cast h
    refine (X.three_load_large hd h).trans_le ?_
    rw [div_le_iff₀ (by positivity : 0 < 2 * (Fintype.card G : ℝ))]
    linarith
  · have hX : 0 ≤ load X := mul_nonneg (scale_pos _).le (norm_nonneg _)
    have hdvd : 3 ∣ Fintype.card G := hd ▸ X.degree_dvd
    apply (pow_lt_pow_iff_left₀ hX (by norm_num : (0 : ℝ) ≤ 17/10) (by decide : (8 : ℕ) ≠ 0)).mp
    exact (X.three_load_identity_pow_le hd (by omega)).trans_lt
      (check_39_to_71 _ hn (lt_of_not_ge h) hdvd)

end TotalProduct.Irrep

#print axioms TotalProduct.Irrep.three_load_large
#print axioms TotalProduct.Irrep.three_load_rotation_tail
#print axioms TotalProduct.Irrep.three_load_from39
