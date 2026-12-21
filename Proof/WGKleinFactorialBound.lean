module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Tactic

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The normalized Klein coefficient increases strictly to two. -/

noncomputable section
open Filter Topology

namespace TotalProduct.Klein

def scaledFactorial (t : ℕ) : ℝ :=
  (27 : ℝ)^t * ((3*t).factorial : ℝ) * ((2*t).factorial : ℝ)^3 /
    ((t.factorial : ℝ)^3 * ((6*t).factorial : ℝ))

private theorem scaledFactorial_succ (t : ℕ) :
    scaledFactorial (t+1) = scaledFactorial t *
      (27 * (2*(t : ℝ)+1)^3 / ((6*(t : ℝ)+1)*(6*(t : ℝ)+3)*(6*(t : ℝ)+5))) := by
  unfold scaledFactorial
  rw [show 3*(t+1) = 3*t+1+1+1 by omega, show 2*(t+1) = 2*t+1+1 by omega,
    show 6*(t+1) = 6*t+1+1+1+1+1+1 by omega, pow_succ (27 : ℝ)]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  field_simp
  ring

theorem scaledFactorial_strictMono : StrictMono scaledFactorial := by
  apply strictMono_nat_of_lt_succ
  intro t
  rw [scaledFactorial_succ, lt_mul_iff_one_lt_right (by unfold scaledFactorial; positivity)]
  rw [lt_div_iff₀ (by positivity)]
  nlinarith only [show 0 ≤ (t : ℝ) by positivity]

private def stirlingFactor (t : ℕ) : ℝ :=
  Real.sqrt (2*(t : ℝ)) * ((t : ℝ)/Real.exp 1)^t

private theorem factorial_eq_stirling (t : ℕ) (ht : 0 < t) :
    (t.factorial : ℝ) = Stirling.stirlingSeq t * stirlingFactor t := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hF : 0 < stirlingFactor t := by unfold stirlingFactor; positivity
  exact (div_mul_cancel₀ _ hF.ne').symm

private theorem stirlingFactor_mul (j t : ℕ) :
    stirlingFactor (j*t) = Real.sqrt j * Real.sqrt (2*(t : ℝ)) *
       (((j : ℝ)^j)^t * (((t : ℝ)/Real.exp 1)^t)^j) := by
  unfold stirlingFactor
  rw [Nat.cast_mul, show 2*((j : ℝ)*t) = j*(2*(t : ℝ)) by ring,
    Real.sqrt_mul (by positivity : 0 ≤ (j : ℝ)), mul_div_assoc, mul_pow,
    pow_mul (j : ℝ), Nat.mul_comm j t, pow_mul ((t : ℝ)/Real.exp 1)]

private theorem stirlingFactor_normalization (t : ℕ) :
    (27 : ℝ)^t * stirlingFactor (3*t) * stirlingFactor (2*t)^3 =
      2 * stirlingFactor t ^ 3 * stirlingFactor (6*t) := by
  rw [stirlingFactor_mul 3, stirlingFactor_mul 2, stirlingFactor_mul 6]
  unfold stirlingFactor
  simp only [Nat.cast_ofNat, show (3:ℝ)^3 = 27 by norm_num,
    show (2:ℝ)^2 = 4 by norm_num, show (6:ℝ)^6 = 46656 by norm_num]
  have hp : (27 : ℝ)^t * 27^t * (4^t)^3 = 46656^t := by
    rw [← pow_mul, Nat.mul_comm t, pow_mul, ← mul_pow, ← mul_pow]
    norm_num
  have hs : Real.sqrt (6 : ℝ) = Real.sqrt 3 * Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [hs]
  linear_combination
    (Real.sqrt (2*(t : ℝ)))^4 * (((t : ℝ)/Real.exp 1)^t)^9 *
      (Real.sqrt 2 * Real.sqrt 3 * ((Real.sqrt 2)^2 * hp +
        (46656 : ℝ)^t * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)))

private theorem scaledFactorial_normalization (t : ℕ) (ht : 0 < t) :
    scaledFactorial t = 2 * (Stirling.stirlingSeq (3*t) * Stirling.stirlingSeq (2*t)^3) /
      (Stirling.stirlingSeq t ^3 * Stirling.stirlingSeq (6*t)) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hF (j : ℕ) (hj : 0 < j) : 0 < stirlingFactor (j*t) := by
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    unfold stirlingFactor
    rw [Nat.cast_mul]
    positivity
  have hs (j : ℕ) (hj : 0 < j) : 0 < Stirling.stirlingSeq (j*t) := by
    unfold Stirling.stirlingSeq
    change 0 < (((j*t).factorial : ℝ) / stirlingFactor (j*t))
    exact div_pos (by positivity) (hF j hj)
  have h1 : 0 < stirlingFactor t := by unfold stirlingFactor; positivity
  have hs1 : 0 < Stirling.stirlingSeq t := by simpa using hs 1 (by decide)
  unfold scaledFactorial
  rw [factorial_eq_stirling (3*t) (by omega), factorial_eq_stirling (2*t) (by omega),
    factorial_eq_stirling (6*t) (by omega), factorial_eq_stirling t ht]
  rw [mul_pow, mul_pow]
  calc
    _ = (Stirling.stirlingSeq (3*t) * Stirling.stirlingSeq (2*t)^3) *
      ((27 : ℝ)^t * stirlingFactor (3*t) * stirlingFactor (2*t)^3) /
        ((Stirling.stirlingSeq t ^3 * Stirling.stirlingSeq (6*t)) *
          (stirlingFactor t^3 * stirlingFactor (6*t))) := by ring
    _ = _ := by
      rw [stirlingFactor_normalization]
      field_simp [h1.ne', (hF 6 (by decide)).ne', hs1.ne', (hs 6 (by decide)).ne']

theorem tendsto_scaledFactorial : Tendsto scaledFactorial atTop (𝓝 2) := by
  obtain ⟨a, ha, h⟩ := Stirling.stirlingSeq_has_pos_limit_a
  have hmul (k : ℕ) (hk : 0 < k) : Tendsto (fun t : ℕ => k*t) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    exact (eventually_ge_atTop n).mono fun t ht =>
      ht.trans (Nat.le_mul_of_pos_left _ hk)
  have h₃ := h.comp (hmul 3 (by decide))
  have h₂ := h.comp (hmul 2 (by decide))
  have h₆ := h.comp (hmul 6 (by decide))
  have hh := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).mul
    (h₃.mul (h₂.pow 3))).div ((h.pow 3).mul h₆)
    (by positivity : a^3 * a ≠ 0)
  have hl : (2 : ℝ) * (a * a^3) / (a^3 * a) = 2 := by field_simp
  rw [hl] at hh
  apply hh.congr'
  exact (eventually_gt_atTop 0).mono fun t ht => (scaledFactorial_normalization t ht).symm

theorem scaledFactorial_lt_two (t : ℕ) : scaledFactorial t < 2 :=
  (scaledFactorial_strictMono (Nat.lt_succ_self t)).trans_le
    (scaledFactorial_strictMono.monotone.ge_of_tendsto tendsto_scaledFactorial (t+1))

end TotalProduct.Klein

#print axioms TotalProduct.Klein.scaledFactorial_lt_two
