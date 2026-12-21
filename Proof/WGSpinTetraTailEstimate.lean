module

public import Proof.WGSpinCentralRemainder

@[expose] public section

/-! The unconditional effective tail estimate for the tetrahedral moments. -/
noncomputable section
namespace TP144.Qu
open MeasureTheory

theorem tetraMomentTail_proved : TetraMomentTail := by
  apply tetraMomentTail_of_central_integral
  intro r hr
  let Q := 2*r-1
  let q := 2*(r:ℝ)
  let a := 1+1/(6*q)
  let c := 3/4+1/(12*q)
  have hQ : 80 ≤ Q := by dsimp [Q]; omega
  have hQ₀ : 0 < Q := by omega
  have hq : 0 < q := by dsimp [q]; exact_mod_cast (show 0 < 2*r by omega)
  have hqQ : q = (Q:ℝ)+1 := by
    unfold q Q
    rw [Nat.cast_sub (by omega : 1 ≤ 2*r)]
    push_cast
    ring
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ₀
  have hq81 : (81:ℝ) ≤ q := by rw [hqQ]; linarith [show (80:ℝ) ≤ Q by exact_mod_cast hQ]
  have hc : c ≤ 19/25 := by
    have hb : 1/(12*q) ≤ (1:ℝ)/972 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    unfold c
    linarith
  have hJ : centralJ Q ≤ 1-5/(6*(Q:ℝ))+23/(Q:ℝ)^2 := by
    calc
      _ ≤ 1-5/(6*(Q:ℝ))+8/(Q:ℝ)^2+centralRemainder Q := centralJ_le_remainder hQ
      _ ≤ 1-5/(6*(Q:ℝ))+8/(Q:ℝ)^2+15/(Q:ℝ)^2 := add_le_add le_rfl (centralRemainder_le hQ)
      _ = _ := by ring
  have hK := centralK_weighted_le hQ₀ (show 0 ≤ c by unfold c; positivity) hc
  refine (tetraCentral_le_averages r (by omega)).trans ?_
  change (q/(Q:ℝ))*(a*centralJ Q+c*centralK Q) ≤ 1+1/(3*(Q:ℝ))+30/(Q:ℝ)^2
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hJ (show 0 ≤ a by unfold a; positivity)) hK)
    (by positivity : 0 ≤ q/(Q:ℝ))).trans ?_
  have ha : (q/(Q:ℝ))*a = 1+7/(6*(Q:ℝ)) := by unfold a; rw [hqQ]; field_simp [hQ'.ne']; ring
  have hb : q/(Q:ℝ) = 1+1/(Q:ℝ) := by rw [hqQ, add_div, div_self hQ'.ne']
  calc
    _ = ((q/(Q:ℝ))*a)*(1-5/(6*(Q:ℝ))+23/(Q:ℝ)^2)+(q/(Q:ℝ))*7/(Q:ℝ)^2 := by ring
    _ ≤ _ := by rw [ha,hb]; exact tetraTail_central_comparison (by exact_mod_cast hQ)

end TP144.Qu

#print axioms TP144.Qu.tetraMomentTail_proved
