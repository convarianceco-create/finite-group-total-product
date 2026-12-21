module

public import Proof.WGSpinPolarKernel
public import Proof.WGSpinPolarMeasure

@[expose] public section

/-! The normalized tetrahedral contribution in polar form. -/
noncomputable section
namespace TP144.Qu
open MeasureTheory Set

def polarTetraSupport : Set (ℝ × ℝ) := polarCoord.symm ⁻¹' centeredRegion

theorem polarTetraSupport_closed : IsClosed polarTetraSupport :=
  centeredRegion_closed.preimage continuous_polarCoord_symm

theorem mem_polarTetraSupport_iff (p : ℝ × ℝ) : p ∈ polarTetraSupport ↔
    (polarZ p.1 p.2, polarY p.1 p.2) ∈ simplexRegion := by
  simp only [polarTetraSupport, centeredRegion, mem_preimage, centeredAffine,
    polarCoord_symm_apply, polarY, polarZ]

theorem polarTetraSupport_radius_le_one {p : ℝ × ℝ} (hp : p ∈ polarTetraSupport) : |p.1| ≤ 1 := by
  have h := (mem_polarTetraSupport_iff p).mp hp
  have hyz : polarY p.1 p.2 + polarZ p.1 p.2 ≤ 1 := by linarith [h.2.2]
  have hd := centered_mem_unit_disk_of_simplex h.2.1 h.1.1 hyz
  have he : (p.1*Real.cos p.2)^2+(p.1*Real.sin p.2)^2 = p.1^2 := by
    linear_combination p.1^2 * Real.sin_sq_add_cos_sq p.2
  rw [he] at hd
  simpa only [abs_one] using (sq_le_sq (b:=(1:ℝ))).mp (by simpa using hd)

theorem mem_polarTetraSupport_of_small {t θ : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1/2) :
    (t,θ) ∈ polarTetraSupport := by
  have he : (t*Real.cos θ)^2+(t*Real.sin θ)^2 = t^2 := by
    linear_combination t^2 * Real.sin_sq_add_cos_sq θ
  obtain ⟨hy,hz,hs⟩ := centered_mem_simplex_of_small_disk (u:=t*Real.cos θ) (v:=t*Real.sin θ)
    (by rw [he]; nlinarith [mul_nonneg ht (sub_nonneg.mpr ht₁)])
  apply (mem_polarTetraSupport_iff (t,θ)).mpr
  exact ⟨⟨hz,by dsimp [polarZ]; linarith⟩, hy, by dsimp [polarY,polarZ]; linarith⟩

def polarTetraKernel (r : ℕ) (p : ℝ × ℝ) : ℝ :=
  p.1 * (radialL p.1 (Real.cos (3*p.2))^(2*r-1) * radialAmplitude (2*(r:ℝ)) p.1 (Real.cos (3*p.2)))

theorem continuous_polarTetraKernel (r : ℕ) : Continuous (polarTetraKernel r) := by
  unfold polarTetraKernel radialL radialP radialD radialAmplitude
  fun_prop

theorem tetraHalfLoad_half_eq_polar (r : ℕ) (hr : 0 < r) :
    (tetraHalfLoad r (tetraMoment r) : ℝ)/2 = (3*(r:ℝ)/Real.pi) *
      ∫ p in polarCoord.target, polarTetraSupport.indicator (polarTetraKernel r) p := by
  let f (p : ℝ × ℝ) := tetraSimplexKernel r p.1 p.2
  have hf : Continuous f := by
    unfold f tetraSimplexKernel simplexTetraFactor simplexTetraDerivative simplexTriple simplexPairwise
    fun_prop
  rw [tetraHalfLoad_eq_simplexIntegral r hr, ← integral_simplexRegion f hf, integral_centered_polar]
  let h (p : ℝ × ℝ) := p.1 * centeredRegion.indicator (f ∘ centeredAffine) (polarCoord.symm p)
  have he : (3:ℝ)^(9*r) * (∫ p in polarCoord.target, h p) =
      ((16:ℝ)^(2*r)*(36*(r:ℝ)*Real.sqrt 3)) *
        ∫ p in polarCoord.target, polarTetraSupport.indicator (polarTetraKernel r) p := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    apply setIntegral_congr_fun polarCoord.open_target.measurableSet
    intro p _
    by_cases hp : p ∈ polarTetraSupport
    · have hcen : polarCoord.symm p ∈ centeredRegion := hp
      have htri := (mem_polarTetraSupport_iff p).mp hp
      have hs : 0 ≤ simplexTriple (polarZ p.1 p.2) (polarY p.1 p.2) := by
        have hx : 0 ≤ 1-polarY p.1 p.2-polarZ p.1 p.2 := by linarith [htri.2.2]
        exact mul_nonneg (mul_nonneg hx htri.2.1) htri.1.1
      dsimp only [h]
      rw [indicator_of_mem hcen, indicator_of_mem hp]
      change (3:ℝ)^(9*r) * (p.1 * tetraSimplexKernel r (polarZ p.1 p.2) (polarY p.1 p.2)) = _
      rw [mul_left_comm ((3:ℝ)^(9*r)) p.1, polar_tetra_kernel r hr p.1 p.2 hs]
      unfold polarTetraKernel
      ring
    · have hcen : polarCoord.symm p ∉ centeredRegion := hp
      dsimp only [h]
      rw [indicator_of_notMem hcen, indicator_of_notMem hp, mul_zero, mul_zero, mul_zero]
  change (3:ℝ)^(9*r)/(4*Real.pi*16^(2*r))*((2*Real.sqrt 3/9)*(∫ p in polarCoord.target, h p))/2 = _
  calc
    _ = (2*Real.sqrt 3/9)/(8*Real.pi*16^(2*r))*((3:ℝ)^(9*r)*(∫ p in polarCoord.target, h p)) := by ring
    _ = _ := by
      rw [he]
      have hc : (2*Real.sqrt 3/9)/(8*Real.pi*16^(2*r)) * ((16:ℝ)^(2*r)*(36*(r:ℝ)*Real.sqrt 3)) =
          (r:ℝ)*(Real.sqrt 3)^2/Real.pi := by
        field_simp [Real.pi_ne_zero]
        ring
      rw [← mul_assoc, hc, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      ring

end TP144.Qu

#print axioms TP144.Qu.polarTetraSupport_radius_le_one
#print axioms TP144.Qu.mem_polarTetraSupport_of_small
#print axioms TP144.Qu.tetraHalfLoad_half_eq_polar
