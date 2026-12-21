module

public import Proof.WGHigherBiasBound

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! An elementary polynomial envelope for the normalized principal-minor weights. -/

noncomputable section
open Finset

namespace TotalProduct.Irrep

open DirectionMoments

def relativeMinorWeight (r m j : ℕ) : ℝ :=
  (1 - (j : ℝ)/(r+1)) * (((m-j+r).choose r : ℝ) / ((m+r).choose r : ℝ))

private def commonWeight (r m : ℕ) : ℝ := (r+1) * ((m+r).choose r : ℝ)

private theorem choose_pos_cast (r m : ℕ) : (0 : ℝ) < (m+r).choose r := by
  exact_mod_cast Nat.choose_pos (Nat.le_add_left r m)

private theorem relative_nonneg {r m j : ℕ} (hj : j ≤ r+1) : 0 ≤ relativeMinorWeight r m j := by
  have h : (j : ℝ) ≤ r+1 := by exact_mod_cast hj
  exact mul_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr h)) (by positivity)

private theorem relative_le {r m j : ℕ} (hj : j ≤ r+1) :
    relativeMinorWeight r m j ≤ 1 - (j : ℝ)/(r+1) := by
  have h : (j : ℝ) ≤ r+1 := by exact_mod_cast hj
  have he : ((m-j+r).choose r : ℝ) ≤ (m+r).choose r := by
    exact_mod_cast Nat.choose_le_choose r (by omega : m-j+r ≤ m+r)
  unfold relativeMinorWeight
  exact mul_le_of_le_one_right (sub_nonneg.mpr ((div_le_one (by positivity)).mpr h))
    ((div_le_one (choose_pos_cast r m)).mpr he)

private theorem relative_antitone {r m i j : ℕ} (hij : i ≤ j) (hj : j ≤ r+1) :
    relativeMinorWeight r m j ≤ relativeMinorWeight r m i := by
  have h : (j : ℝ) ≤ r+1 := by exact_mod_cast hj
  have h' : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hc : ((m-j+r).choose r : ℝ) ≤ (m-i+r).choose r := by
    exact_mod_cast Nat.choose_le_choose r (by omega : m-j+r ≤ m-i+r)
  unfold relativeMinorWeight
  exact mul_le_mul (sub_le_sub_left (div_le_div_of_nonneg_right h' (by positivity)) 1)
    (div_le_div_of_nonneg_right hc (choose_pos_cast r m).le) (by positivity)
    (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (h'.trans h)))

private theorem relative_zero (r m : ℕ) : relativeMinorWeight r m 0 = 1 := by
  simp [relativeMinorWeight, (choose_pos_cast r m).ne']

private theorem relative_end (r m : ℕ) : relativeMinorWeight r m (r+1) = 0 := by
  have h : (r+1 : ℝ) ≠ 0 := by positivity
  simp [relativeMinorWeight, Nat.cast_succ, h]

def paperMinorNorm (r m : ℕ) : ℝ :=
  (∑ j : Fin (r+1), (relativeMinorWeight r m j.val - relativeMinorWeight r m (j.val+1))^2) +
    ∑ j : Fin r, (j.val : ℝ) * (relativeMinorWeight r m (j.val+1))^2

private theorem sum_differences (f : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ range n, (f j - f (j+1))) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

theorem paperMinorNorm_le (r m : ℕ) (hr : 3 ≤ r) : paperMinorNorm r m ≤ (r+1 : ℝ)^2/4 := by
  let c := relativeMinorWeight r m
  have hc1 {j : ℕ} (hj : j ≤ r+1) : c j ≤ 1 :=
    (relative_le hj).trans (sub_le_self _ (by positivity))
  have hdiff : (∑ j : Fin (r+1), (c j.val - c (j.val+1))^2) ≤ 1 := by
    calc
      _ ≤ ∑ j : Fin (r+1), (c j.val - c (j.val+1)) := by
        refine sum_le_sum fun j _ => ?_
        have hj : j.val+1 ≤ r+1 := j.isLt
        have hl : 0 ≤ c j.val - c (j.val+1) := sub_nonneg.mpr (relative_antitone (by omega) hj)
        have hu : c j.val - c (j.val+1) ≤ 1 :=
          (sub_le_self _ (relative_nonneg hj)).trans (hc1 (by omega))
        nlinarith only [mul_nonneg hl (sub_nonneg.mpr hu)]
      _ = 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun j => c j - c (j+1)) (r+1), sum_differences]
        simp only [c, relative_zero, relative_end, sub_zero]
  have hmove : (∑ j : Fin r, (j.val : ℝ) * (c (j.val+1))^2) ≤ r * ((r+1 : ℝ)/4) := by
    calc
      _ ≤ ∑ _ : Fin r, ((r+1 : ℝ)/4) := by
        refine sum_le_sum fun j _ => ?_
        have hj : j.val+1 ≤ r+1 := by omega
        have hsq : (c (j.val+1))^2 ≤ c (j.val+1) := by
          nlinarith only [mul_nonneg (relative_nonneg (m := m) hj) (sub_nonneg.mpr (hc1 hj))]
        have hc := hsq.trans (relative_le (m := m) hj)
        refine (mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ j.val)).trans ?_
        have hp : 0 < (r+1 : ℝ) := by positivity
        rw [Nat.cast_succ]
        have he : (j.val : ℝ) * (1 - ((j.val : ℝ)+1)/(r+1)) =
            ((j.val : ℝ) * ((r+1)-((j.val : ℝ)+1)))/(r+1) := by
          field_simp
        rw [he, div_le_iff₀ hp]
        nlinarith only [sq_nonneg (2*(j.val : ℝ) - (r+1 : ℝ)), show (0 : ℝ) ≤ j.val by positivity]
      _ = _ := by simp
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  exact (add_le_add hdiff hmove).trans (by nlinarith only [hr'])

private theorem combinedWeight_factor (r m j : ℕ) :
    combinedWeight r m j = (commonWeight r m : ℂ) * (-1)^j * (relativeMinorWeight r m j : ℂ) := by
  have h : commonWeight r m * relativeMinorWeight r m j =
      ((r+1 : ℝ) - j) * ((m-j+r).choose r : ℝ) := by
    unfold commonWeight relativeMinorWeight
    field_simp (disch := first | exact (choose_pos_cast r m).ne' | positivity)
  have hc := congrArg Complex.ofReal h
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_one] at hc
  unfold combinedWeight
  linear_combination -((-1 : ℂ)^j) * hc

theorem appendixNorm_le (r m : ℕ) : appendixNorm r m ≤ (commonWeight r m)^2 * paperMinorNorm r m := by
  let c := relativeMinorWeight r m
  let K := commonWeight r m
  have hd (j : ℕ) : ‖combinedWeight r m j + combinedWeight r m (j+1)‖^2 = K^2 * (c j - c (j+1))^2 := by
    have h : combinedWeight r m j + combinedWeight r m (j+1) = (K : ℂ) * (-1)^j * ((c j - c (j+1) : ℝ) : ℂ) := by
      rw [combinedWeight_factor, combinedWeight_factor, pow_succ, Complex.ofReal_sub]
      change _ = (commonWeight r m : ℂ) * _ * _
      dsimp only [c]
      ring
    rw [h, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, mul_pow,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have hs (j : ℕ) : ‖combinedWeight r m j‖^2 = K^2 * (c j)^2 := by
    rw [combinedWeight_factor, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
      mul_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  simp only [appendixNorm, paperMinorNorm, hd, hs]
  change _ ≤ K^2 * _
  rw [mul_add, mul_sum, mul_sum]
  apply add_le_add le_rfl
  refine sum_le_sum fun j _ => ?_
  have hn : (1 : ℝ) ≤ ((r-j.val : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt j.isLt
  calc
    _ ≤ (j.val : ℝ) * (K^2 * (c (j.val+1))^2) :=
      mul_le_mul_of_nonneg_right (div_le_self (by positivity) hn) (by positivity)
    _ = _ := by ring

end TotalProduct.Irrep

#print axioms TotalProduct.Irrep.paperMinorNorm_le
#print axioms TotalProduct.Irrep.appendixNorm_le
