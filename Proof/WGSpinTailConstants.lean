module

public import Proof.WGSpinRowReduction

@[expose] public section

/-! The rational comparisons at the end of the tetrahedral tail estimate. -/
noncomputable section
namespace TP144.Qu

def tetraTailBound (Q : ℕ) : ℝ :=
  1 + 1/(3*(Q : ℝ)) + 30/(Q : ℝ)^2 + (9/2:ℝ)*((Q : ℝ)+1)*(19/25:ℝ)^Q

theorem tetraTail_central_comparison {Q : ℝ} (hQ : 80 ≤ Q) :
    (1+7/(6*Q))*(1-5/(6*Q)+23/Q^2)+(1+1/Q)*7/Q^2 ≤ 1+1/(3*Q)+30/Q^2 := by
  have hp : 0 < Q := by linarith
  apply sub_nonneg.mp
  rw [show 1+1/(3*Q)+30/Q^2 - ((1+7/(6*Q))*(1-5/(6*Q)+23/Q^2)+(1+1/Q)*7/Q^2) =
      ((35:ℝ)/36-(203/6:ℝ)/Q)/Q^2 by field_simp [hp.ne']; ring]
  apply div_nonneg _ (sq_nonneg Q)
  apply sub_nonneg.mpr
  exact (div_le_iff₀ hp).mpr (by linarith)

private theorem tetraTail_exterior_decreases {Q : ℕ} (hQ : 80 ≤ Q) :
    (9/2:ℝ)*((Q : ℝ)+1)*(19/25:ℝ)^Q ≤ (9/2:ℝ)*81*(19/25:ℝ)^80 := by
  induction Q, hQ using Nat.le_induction with
  | base => norm_num
  | succ Q hQ ih =>
    have h' : (80:ℝ) ≤ Q := by exact_mod_cast hQ
    refine le_trans ?_ ih
    rw [Nat.cast_succ, pow_succ]
    calc
      (9/2:ℝ)*((Q : ℝ)+1+1)*((19/25:ℝ)^Q*(19/25:ℝ)) =
          ((9/2:ℝ)*((Q:ℝ)+2)*(19/25:ℝ))*(19/25:ℝ)^Q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem tetraTailBound_lt {Q : ℕ} (hQ : 80 ≤ Q) : tetraTailBound Q < 1009/1000 := by
  have h₀ : (80:ℝ) ≤ Q := by exact_mod_cast hQ
  have hp : (0:ℝ) < Q := by linarith
  have h₁ : 1/(3*(Q : ℝ)) ≤ (1:ℝ)/240 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h₂ : 30/(Q : ℝ)^2 ≤ (30:ℝ)/6400 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    nlinarith [sq_nonneg ((Q:ℝ)-80)]
  have h₃ := tetraTail_exterior_decreases hQ
  have h₄ : (9/2:ℝ)*81*(19/25:ℝ)^80 < 1/1000000 := by norm_num
  unfold tetraTailBound
  linarith

theorem tetraMomentTail_of_bound
    (h : ∀ r : ℕ, 41 ≤ r → (tetraHalfLoad r (tetraMoment r) : ℝ)/2 ≤ tetraTailBound (2*r-1)) :
    TetraMomentTail := by
  intro r hr
  have hb := (h r hr).trans_lt (tetraTailBound_lt (by omega : 80 ≤ 2*r-1))
  have he : (tetraHalfLoad r (tetraMoment r) : ℝ) ≤ (2018:ℝ)/1000 := by linarith
  apply (Rat.cast_le (K := ℝ)).mp
  simpa only [Rat.cast_div, Rat.cast_ofNat] using he

end TP144.Qu

#print axioms TP144.Qu.tetraTail_central_comparison
#print axioms TP144.Qu.tetraTailBound_lt
#print axioms TP144.Qu.tetraMomentTail_of_bound
