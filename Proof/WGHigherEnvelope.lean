module

public import Proof.WGMinorEnvelope
public import Proof.WGHigherFinite
public import Proof.WGThreeTail
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-! A uniform large-order estimate for all degrees at least three. -/

noncomputable section
open Finset

namespace TotalProduct.Irrep

def higherEnvelope (n r : ℕ) : ℝ :=
  ((r+1 : ℝ)^2/4) * ((n+r).choose r : ℝ)^2 * (n : ℝ)^r /
    ((r+1 : ℝ)^n * (n.descFactorial r : ℝ))

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (Y : Irrep G)

theorem bias_sq_le_higherEnvelope {r : ℕ} (hd : Y.d = r+1)
    (hr : 3 ≤ r) (hn : r ≤ Fintype.card G) :
    ‖Y.bias‖^2 ≤ higherEnvelope (Fintype.card G) r := by
  let n := Fintype.card G
  let D : ℝ := r+1
  have hD : 0 < D := by dsimp [D]; positivity
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hd' : (Y.d : ℝ) = D := by rw [hd, Nat.cast_succ]
  have h := Y.higher_bias_bound hd ∅ (by simp) (by simpa using hn)
  simp only [card_compl, card_empty, Nat.sub_zero, Nat.cast_zero, sub_zero, hd'] at h
  change (n.descFactorial r : ℝ) * (D * ‖Y.bias‖)^2 ≤
    ((n : ℝ)/D)^r * appendixNorm r n * (((n : ℝ)/D)/n)^(n-r) at h
  rw [show ((n : ℝ)/D)/n = 1/D by field_simp] at h
  have ha := appendixNorm_le r n
  change appendixNorm r n ≤ (D * ((n+r).choose r : ℝ))^2 * paperMinorNorm r n at ha
  have hA := ha.trans (mul_le_mul_of_nonneg_left (paperMinorNorm_le r n hr) (sq_nonneg _))
  have h' := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ ((n : ℝ)/D)^r))
    (by positivity : 0 ≤ (1/D)^(n-r)))
  have hf : (0 : ℝ) < n.descFactorial r := by exact_mod_cast Nat.descFactorial_pos.mpr hn
  apply (mul_le_mul_iff_right₀ (mul_pos hf (sq_pos_of_pos hD))).mp
  calc
    _ = (n.descFactorial r : ℝ) * (D * ‖Y.bias‖)^2 := by ring
    _ ≤ _ := h'
    _ = ((n.descFactorial r : ℝ) * D^2) * higherEnvelope n r := by
      have he : D^r * D^(n-r) = D^n := by rw [← pow_add, Nat.add_sub_of_le hn]
      change ((n : ℝ)/D)^r * ((D * ((n+r).choose r : ℝ))^2 * (D^2/4)) * (1/D)^(n-r) =
        ((n.descFactorial r : ℝ) * D^2) *
          (D^2/4 * ((n+r).choose r : ℝ)^2 * (n : ℝ)^r / (D^n * (n.descFactorial r : ℝ)))
      rw [div_pow, div_pow, one_pow, ← he]
      field_simp

private theorem higherEnvelope_step_eq (n r : ℕ) (hn : r < n) :
    higherEnvelope n (r+1) = higherEnvelope n r *
      (((r+2 : ℝ)/(r+1))^2 * (((n : ℝ)+r+1)/(r+1))^2 *
       ((n : ℝ)/(n-r : ℕ)) * (((r+1 : ℝ)/(r+2))^n)) := by
  have hc : ((n+(r+1)).choose (r+1) : ℝ) * (r+1) =
      ((n : ℝ)+r+1) * ((n+r).choose r : ℝ) := by
    exact_mod_cast (show (n+(r+1)).choose (r+1) * (r+1) =
      (n+r+1) * (n+r).choose r by
        rw [← Nat.add_assoc]
        exact (Nat.add_one_mul_choose_eq (n+r) r).symm)
  have hC := (eq_div_iff (by positivity : (r+1 : ℝ) ≠ 0)).2 hc
  have hsub : (0 : ℝ) < (n-r : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hn
  have hf : (0 : ℝ) < n.descFactorial r := by exact_mod_cast Nat.descFactorial_pos.mpr hn.le
  unfold higherEnvelope
  rw [hC, Nat.descFactorial_succ, Nat.cast_mul, pow_succ (n : ℝ) r]
  rw [Nat.cast_succ, show (r+1+1 : ℝ) = r+2 by ring]
  simp only [div_pow]
  field_simp

private theorem exp_dominates {z : ℝ} (hz : 6 ≤ z) : (135/32 : ℝ) * z^2 ≤ Real.exp z := by
  have hz₀ : 0 ≤ z := by linarith
  have hp3 : 6 * z^2 ≤ z^3 := by
    calc
      _ ≤ z * z^2 := mul_le_mul_of_nonneg_right hz (sq_nonneg _)
      _ = _ := by ring
  have hp4 : 36 * z^2 ≤ z^4 := by
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6) hz 2) (sq_nonneg z)
    convert h using 1 <;> ring
  have hp5 : 216 * z^2 ≤ z^5 := by
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6) hz 3) (sq_nonneg z)
    convert h using 1 <;> ring
  have h := Real.sum_le_exp_of_nonneg hz₀ 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith [sq_nonneg z]

theorem higherEnvelope_step (n r : ℕ) (hr : 3 ≤ r) (hn : (r+2)*(r+3) ≤ n) :
    higherEnvelope n (r+1) ≤ higherEnvelope n r := by
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hn' : (r+2 : ℝ)*(r+3) ≤ n := by exact_mod_cast hn
  have hnr : (r : ℝ) < n := by nlinarith [sq_nonneg (r : ℝ)]
  have hnr' : r < n := by exact_mod_cast hnr
  have h6r : 6 * (r : ℝ) ≤ n := by
    nlinarith [mul_nonneg (show 0 ≤ (r : ℝ) by positivity) (show 0 ≤ (r : ℝ)-1 by linarith)]
  have hD : 0 < (r+1 : ℝ) := by positivity
  have hD' : 0 < (r+2 : ℝ) := by positivity
  have hn₀ : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity : 0 ≤ (r : ℝ)) hnr
  let z : ℝ := (n : ℝ)/(r+2)
  have hz : 6 ≤ z := by
    apply (le_div_iff₀ hD').2
    rw [mul_comm (6 : ℝ)]
    exact (mul_le_mul_of_nonneg_left (by linarith : (6 : ℝ) ≤ r+3) hD'.le).trans hn'
  have hz₀ : 0 ≤ z := by linarith
  have hA : (r+2 : ℝ)/(r+1) ≤ 5/4 := by rw [div_le_iff₀ hD]; linarith
  have hB : ((n : ℝ)+r+1)/(r+1) ≤ (3/2)*z := by
    calc
      _ = 1 + z * ((r+2 : ℝ)/(r+1)) := by dsimp [z]; field_simp; ring
      _ ≤ 1 + z * (5/4) := add_le_add_right (mul_le_mul_of_nonneg_left hA hz₀) 1
      _ ≤ _ := by linarith
  have hC : (n : ℝ)/(n-r : ℕ) ≤ 6/5 := by
    rw [Nat.cast_sub hnr'.le, div_le_iff₀ (sub_pos.mpr hnr)]
    linarith
  have hE : (((r+1 : ℝ)/(r+2))^n) ≤ Real.exp (-z) := by
    have hzn : z ≤ n := div_le_self hn₀.le (by linarith : (1 : ℝ) ≤ r+2)
    have he : (1 : ℝ) - z/n = (r+1 : ℝ)/(r+2) := by dsimp [z]; field_simp; ring
    rw [← he]
    exact Real.one_sub_div_pow_le_exp_neg hzn
  have hproduct : (((r+2 : ℝ)/(r+1))^2 * (((n : ℝ)+r+1)/(r+1))^2 *
      ((n : ℝ)/(n-r : ℕ)) * (((r+1 : ℝ)/(r+2))^n)) ≤ 1 := by
    calc
      _ ≤ (5/4 : ℝ)^2 * ((3/2)*z)^2 * (6/5) * Real.exp (-z) := by
        have hsub : (0 : ℝ) ≤ (n-r : ℕ) := by positivity
        gcongr
      _ = ((135/32)*z^2) * Real.exp (-z) := by ring
      _ ≤ Real.exp z * Real.exp (-z) := mul_le_mul_of_nonneg_right (exp_dominates hz) (by positivity)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [higherEnvelope_step_eq n r hnr']
  exact mul_le_of_le_one_right (by unfold higherEnvelope; positivity) hproduct

theorem higherEnvelope_le_four (n r : ℕ) (hr : 3 ≤ r) (hn : (r+1)*(r+2) ≤ n) :
    higherEnvelope n r ≤ higherEnvelope n 3 := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases he : r+1 = 3
    · rw [he]
    · have hr' : 3 ≤ r := by omega
      have hh : (r+2)*(r+3) ≤ n := hn
      have hm : (r+1)*(r+2) ≤ (r+2)*(r+3) := Nat.mul_le_mul (by omega) (by omega)
      exact (higherEnvelope_step n r hr' hh).trans (ih hr' (hm.trans hh))

end TotalProduct.Irrep

#print axioms TotalProduct.Irrep.bias_sq_le_higherEnvelope
#print axioms TotalProduct.Irrep.higherEnvelope_le_four
