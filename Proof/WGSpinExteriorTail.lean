module

public import Proof.WGSpinPolarTail
public import Proof.WGSpinTailConstants

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Bound the exterior contribution and expose the remaining central integral. -/
noncomputable section
namespace TP144.Qu
open MeasureTheory Set

def polarCentral : Set (ℝ × ℝ) := Ioc 0 (1/2) ×ˢ Ioo (-Real.pi) Real.pi

def polarExterior : Set (ℝ × ℝ) := (polarCoord.target ∩ polarTetraSupport) \ polarCentral

private def polarBox : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-Real.pi) Real.pi

private theorem polarCentral_subset : polarCentral ⊆ polarCoord.target ∩ polarTetraSupport := by
  intro p hp
  exact ⟨⟨hp.1.1,hp.2⟩, mem_polarTetraSupport_of_small hp.1.1.le hp.1.2⟩

private theorem polarBox_compact : IsCompact polarBox := isCompact_Icc.prod isCompact_Icc

private theorem polarRegion_subset_box : polarCoord.target ∩ polarTetraSupport ⊆ polarBox := by
  intro p hp
  exact ⟨⟨hp.1.1.le, (abs_le.mp (polarTetraSupport_radius_le_one hp.2)).2⟩,
    hp.1.2.1.le, hp.1.2.2.le⟩

private theorem polarExterior_measurable : MeasurableSet polarExterior :=
  (polarCoord.open_target.measurableSet.inter polarTetraSupport_closed.measurableSet).diff
    (measurableSet_Ioc.prod measurableSet_Ioo)

private theorem polarBox_integral_radius : (∫ p in polarBox, (p.1 : ℝ)) = Real.pi := by
  have ht : (∫ t in Icc (0:ℝ) 1, t) = 1/2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    rw [show (fun t : ℝ => t) = (fun t : ℝ => t^1) by funext t; simp]
    rw [integral_pow]
    norm_num
  have hθ : (∫ θ in Icc (-Real.pi) Real.pi, (1:ℝ)) = 2*Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
    change (volume (Icc (-Real.pi) Real.pi)).toReal = _
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  have hb := setIntegral_prod_mul (μ:=volume) (ν:=volume) (fun t : ℝ => t) (fun _ : ℝ => (1:ℝ))
    (Icc 0 1) (Icc (-Real.pi) Real.pi)
  simp only [mul_one, ht, hθ] at hb
  change (∫ p in polarBox, p.1 ∂(volume.prod volume)) = _
  rw [polarBox, hb]
  ring

private theorem polarExterior_kernel_le (r : ℕ) (hr : 0 < r) {p : ℝ × ℝ} (hp : p ∈ polarExterior) :
    polarTetraKernel r p ≤ (3:ℝ)*(19/25:ℝ)^(2*r-1)*p.1 := by
  have hbox := polarRegion_subset_box hp.1
  have ht₀ : 0 ≤ p.1 := hbox.1.1
  have ht₁ : p.1 ≤ 1 := hbox.1.2
  have ht : 1/2 ≤ p.1 := by
    by_contra! hn
    exact hp.2 ⟨⟨hp.1.1.1, hn.le⟩,hp.1.1.2⟩
  let z := Real.cos (3*p.2)
  have hz₀ : -1 ≤ z := Real.neg_one_le_cos _
  have hz₁ : z ≤ 1 := Real.cos_le_one _
  have hD : 0 ≤ radialD p.1 z := by
    have h₃ : p.1^3 ≤ 1 := pow_le_one₀ ht₀ ht₁
    have h₄ := mul_le_mul_of_nonneg_left hz₀ (pow_nonneg ht₀ 3)
    unfold radialD
    linarith [pow_nonneg ht₀ 4]
  have hL : 0 ≤ radialL p.1 z := mul_nonneg (Real.sqrt_nonneg _) hD
  have hL' := pow_le_pow_left₀ hL (radialL_exterior ht ht₁ hz₀ hz₁) (2*r-1)
  have hq : 1 ≤ 2*(r:ℝ) := by exact_mod_cast (show 1 ≤ 2*r by omega)
  have hR := radialAmplitude_le_three hq ht₀ ht₁ hz₁
  have he := (mul_le_mul_of_nonneg_left hR (pow_nonneg hL _)).trans
    (mul_le_mul_of_nonneg_right hL' (by norm_num : (0:ℝ) ≤ 3))
  calc
    _ ≤ p.1*((19/25:ℝ)^(2*r-1)*3) := mul_le_mul_of_nonneg_left he ht₀
    _ = _ := by ring

theorem tetraPolarExterior_le (r : ℕ) (hr : 0 < r) :
    (3*(r:ℝ)/Real.pi)*(∫ p in polarExterior, polarTetraKernel r p) ≤
      9*(r:ℝ)*(19/25:ℝ)^(2*r-1) := by
  let c := (3:ℝ)*(19/25:ℝ)^(2*r-1)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hm := polarBox_compact.isClosed.measurableSet
  have hs : polarExterior ⊆ polarBox := fun _ hp => polarRegion_subset_box hp.1
  have hi : IntegrableOn (polarTetraKernel r) polarExterior :=
    ((continuous_polarTetraKernel r).continuousOn.integrableOn_compact polarBox_compact).mono_set hs
  have hci : IntegrableOn (fun p : ℝ × ℝ => c*p.1) polarBox :=
    (continuous_fst.const_mul c).continuousOn.integrableOn_compact polarBox_compact
  have hle : (∫ p in polarExterior, polarTetraKernel r p) ≤ ∫ p in polarBox, c*p.1 := by
    rw [← integral_indicator polarExterior_measurable, ← integral_indicator hm]
    apply integral_mono ((integrable_indicator_iff polarExterior_measurable).mpr hi)
      ((integrable_indicator_iff hm).mpr hci)
    intro p
    by_cases hp : p ∈ polarExterior
    · rw [indicator_of_mem hp, indicator_of_mem (hs hp)]
      exact polarExterior_kernel_le r hr hp
    · rw [indicator_of_notMem hp]
      by_cases hb : p ∈ polarBox
      · rw [indicator_of_mem hb]
        exact mul_nonneg hc hb.1.1
      · rw [indicator_of_notMem hb]
  calc
    _ ≤ (3*(r:ℝ)/Real.pi)*(∫ p in polarBox, c*p.1) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by
      rw [MeasureTheory.integral_const_mul, polarBox_integral_radius]
      dsimp [c]
      field_simp [Real.pi_ne_zero]
      ring

theorem tetraHalfLoad_half_le_central (r : ℕ) (hr : 0 < r) :
    (tetraHalfLoad r (tetraMoment r) : ℝ)/2 ≤
      (3*(r:ℝ)/Real.pi)*(∫ p in polarCentral, polarTetraKernel r p) +
        9*(r:ℝ)*(19/25:ℝ)^(2*r-1) := by
  have hs : polarCentral ∪ polarExterior = polarCoord.target ∩ polarTetraSupport := by
    ext p
    constructor
    · rintro (hc|he)
      · exact polarCentral_subset hc
      · exact he.1
    · intro hp
      by_cases hc : p ∈ polarCentral
      · exact Or.inl hc
      · exact Or.inr ⟨hp,hc⟩
  have hd : Disjoint polarCentral polarExterior := disjoint_sdiff_right
  have hi : IntegrableOn (polarTetraKernel r) polarBox :=
    (continuous_polarTetraKernel r).continuousOn.integrableOn_compact polarBox_compact
  rw [tetraHalfLoad_half_eq_polar r hr, setIntegral_indicator polarTetraSupport_closed.measurableSet,
    ← hs, setIntegral_union hd polarExterior_measurable
      (hi.mono_set (polarCentral_subset.trans polarRegion_subset_box))
      (hi.mono_set (fun _ hp => polarRegion_subset_box hp.1)), mul_add]
  exact add_le_add le_rfl (tetraPolarExterior_le r hr)

theorem tetraMomentTail_of_central_integral
    (h : ∀ r : ℕ, 41 ≤ r → (3*(r:ℝ)/Real.pi)*(∫ p in polarCentral, polarTetraKernel r p) ≤
      1+1/(3*((2*r-1:ℕ):ℝ))+30/((2*r-1:ℕ):ℝ)^2) : TetraMomentTail := by
  apply tetraMomentTail_of_bound
  intro r hr
  apply (tetraHalfLoad_half_le_central r (by omega)).trans
  unfold tetraTailBound
  rw [show (9/2:ℝ)*(((2*r-1:ℕ):ℝ)+1) = 9*(r:ℝ) by
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2*r)]
    ring]
  exact add_le_add (h r hr) le_rfl

end TP144.Qu

#print axioms TP144.Qu.tetraPolarExterior_le
#print axioms TP144.Qu.tetraHalfLoad_half_le_central
#print axioms TP144.Qu.tetraMomentTail_of_central_integral
