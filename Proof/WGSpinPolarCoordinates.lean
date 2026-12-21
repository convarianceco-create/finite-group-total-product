module

public import Proof.WGSpinTetraIntegral
public import Proof.WGSpinTailPointwise

@[expose] public section

/-! The centered simplex coordinates and the radial polynomials in the tail bound. -/
noncomputable section
namespace TP144.Qu

def centeredY (u v : ℝ) : ℝ := (1-u-Real.sqrt 3*v)/3

def centeredZ (u v : ℝ) : ℝ := (1-u+Real.sqrt 3*v)/3

theorem centered_x (u v : ℝ) : 1-centeredY u v-centeredZ u v = (1+2*u)/3 := by
  unfold centeredY centeredZ
  ring

private theorem centered_yz (u v : ℝ) : centeredY u v * centeredZ u v = ((1-u)^2-3*v^2)/9 := by
  unfold centeredY centeredZ
  linear_combination -(v^2/9)*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

private theorem centered_y_add_z (u v : ℝ) : centeredY u v + centeredZ u v = 2*(1-u)/3 := by
  unfold centeredY centeredZ
  ring

theorem centered_pairwise (u v : ℝ) :
    simplexPairwise (centeredZ u v) (centeredY u v) = (1-(u^2+v^2))/3 := by
  unfold simplexPairwise
  rw [← mul_add, centered_x, centered_y_add_z, centered_yz]
  ring

theorem centered_triple (u v : ℝ) :
    simplexTriple (centeredZ u v) (centeredY u v) = (1-3*(u^2+v^2)+2*(u^3-3*u*v^2))/27 := by
  unfold simplexTriple
  rw [mul_assoc, centered_x, centered_yz]
  ring

theorem centered_mem_simplex_of_small_disk {u v : ℝ} (h : u^2+v^2 ≤ 1/4) :
    0 ≤ centeredY u v ∧ 0 ≤ centeredZ u v ∧ centeredY u v + centeredZ u v ≤ 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hu : |u| ≤ 1/2 := by
    rw [← abs_of_nonneg (show (0:ℝ) ≤ 1/2 by norm_num), ← sq_le_sq]
    nlinarith [sq_nonneg v]
  have hb (w : ℝ) (hw : u^2+w^2 ≤ 1/4) : u+Real.sqrt 3*w ≤ 1 := by
    have he : (u+Real.sqrt 3*w)^2 + (Real.sqrt 3*u-w)^2 = 4*(u^2+w^2) := by
      linear_combination (u^2+w^2)*hs
    have hh : (u+Real.sqrt 3*w)^2 ≤ (1:ℝ)^2 := by nlinarith [sq_nonneg (Real.sqrt 3*u-w)]
    exact (abs_le.mp (by simpa only [abs_one] using sq_le_sq.mp hh)).2
  have h₁ := hb v h
  have h₂ := hb (-v) (by simpa only [neg_sq] using h)
  refine ⟨?_,?_,?_⟩
  · unfold centeredY; linarith
  · unfold centeredZ; linarith
  · rw [centered_y_add_z]
    linarith [(abs_le.mp hu).1]

theorem centered_mem_unit_disk_of_simplex {u v : ℝ}
    (hy : 0 ≤ centeredY u v) (hz : 0 ≤ centeredZ u v) (h : centeredY u v+centeredZ u v ≤ 1) :
    u^2+v^2 ≤ 1 := by
  have hx : 0 ≤ 1-centeredY u v-centeredZ u v := by linarith
  have hp : 0 ≤ simplexPairwise (centeredZ u v) (centeredY u v) := by unfold simplexPairwise; positivity
  rw [centered_pairwise] at hp
  linarith

def polarY (t θ : ℝ) : ℝ := centeredY (t*Real.cos θ) (t*Real.sin θ)

def polarZ (t θ : ℝ) : ℝ := centeredZ (t*Real.cos θ) (t*Real.sin θ)

private theorem polar_square (t θ : ℝ) : (t*Real.cos θ)^2+(t*Real.sin θ)^2 = t^2 := by
  linear_combination t^2*Real.sin_sq_add_cos_sq θ

private theorem polar_cubic (t θ : ℝ) :
    (t*Real.cos θ)^3-3*(t*Real.cos θ)*(t*Real.sin θ)^2 = t^3*Real.cos (3*θ) := by
  rw [Real.cos_three_mul]
  linear_combination -3*t^3*Real.cos θ * Real.sin_sq_add_cos_sq θ

theorem polar_pairwise (t θ : ℝ) : simplexPairwise (polarZ t θ) (polarY t θ) = (1-t^2)/3 := by
  rw [polarY, polarZ, centered_pairwise, polar_square]

theorem polar_triple (t θ : ℝ) : simplexTriple (polarZ t θ) (polarY t θ) = radialP t (Real.cos (3*θ))/27 := by
  rw [polarY, polarZ, centered_triple, polar_square, polar_cubic, radialP]
  ring

theorem polar_tetraFactor (t θ : ℝ) : simplexTetraFactor (polarZ t θ) (polarY t θ) =
    (16/27:ℝ)*radialD t (Real.cos (3*θ)) := by
  rw [simplexTetraFactor, polar_pairwise, polar_triple, radialP, radialD]
  ring

def radialAmplitude (q t z : ℝ) : ℝ :=
  1+1/(6*q)-t^2/8+(3/4+1/(12*q))*t^3*z+(11/32+1/(32*q))*t^4

theorem polar_amplitude (q t θ : ℝ) (hq : q ≠ 0) :
    (11/6+1/(6*q))*radialD t (Real.cos (3*θ)) - (9/32)*simplexTetraDerivative (polarZ t θ) (polarY t θ) =
      radialAmplitude q t (Real.cos (3*θ)) := by
  rw [simplexTetraDerivative, polar_pairwise, polar_triple, radialP, radialD, radialAmplitude]
  field_simp [hq]
  ring

theorem radialAmplitude_central {q t z : ℝ} (hq : 1 ≤ q) (ht : 0 ≤ t) (ht₁ : t ≤ 1/2) :
    radialAmplitude q t z ≤ 1+1/(6*q)+(3/4+1/(12*q))*t^3*z := by
  have hd : 1/(32*q) ≤ (1:ℝ)/32 := by
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hs : t^2 ≤ 1/4 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht₁)]
  have hmul := mul_le_mul_of_nonneg_right (show 11/32+1/(32*q) ≤ (3/8:ℝ) by linarith) (pow_nonneg ht 4)
  have hpow : t^4 ≤ t^2/4 := by nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg t)]
  unfold radialAmplitude
  nlinarith [sq_nonneg t]

end TP144.Qu

#print axioms TP144.Qu.centered_mem_simplex_of_small_disk
#print axioms TP144.Qu.centered_mem_unit_disk_of_simplex
#print axioms TP144.Qu.polar_tetraFactor
#print axioms TP144.Qu.polar_amplitude
#print axioms TP144.Qu.radialAmplitude_central
