module

public import Proof.WGSpinPolarCoordinates
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Area and polar changes of variables for the tetrahedral simplex integral. -/
noncomputable section
namespace TP144.Qu
open MeasureTheory Set

def simplexRegion : Set (ℝ × ℝ) := {p | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 (1-p.1)}

theorem simplexRegion_closed : IsClosed simplexRegion := by
  exact (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd (continuous_const.sub continuous_fst)))

theorem simplexRegion_compact : IsCompact simplexRegion := by
  have hc : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  refine hc.of_isClosed_subset simplexRegion_closed ?_
  rintro ⟨z,y⟩ ⟨hz,hy⟩
  exact ⟨hz,hy.1,hy.2.trans (sub_le_self _ hz.1)⟩

theorem integral_simplexRegion (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    (∫ p in simplexRegion, f p) = ∫ z in (0:ℝ)..1, ∫ y in (0:ℝ)..(1-z), f (z,y) := by
  have hm := simplexRegion_closed.measurableSet
  have hi : Integrable (simplexRegion.indicator f) (volume : Measure (ℝ × ℝ)) :=
    (integrable_indicator_iff hm).mpr (hf.continuousOn.integrableOn_compact simplexRegion_compact)
  rw [← integral_indicator hm]
  change (∫ p, simplexRegion.indicator f p ∂(volume.prod volume)) = _
  rw [integral_prod _ hi]
  have hsec (z : ℝ) : (∫ y, simplexRegion.indicator f (z,y)) =
      (Icc (0:ℝ) 1).indicator (fun z => ∫ y in (0:ℝ)..(1-z), f (z,y)) z := by
    by_cases hz : z ∈ Icc (0:ℝ) 1
    · rw [indicator_of_mem hz, intervalIntegral.integral_of_le (sub_nonneg.mpr hz.2),
        ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      filter_upwards [] with y
      by_cases hy : y ∈ Icc (0:ℝ) (1-z)
      · rw [indicator_of_mem (show (z,y) ∈ simplexRegion from ⟨hz,hy⟩), indicator_of_mem hy]
      · rw [indicator_of_notMem (show (z,y) ∉ simplexRegion from fun h => hy h.2), indicator_of_notMem hy]
    · rw [indicator_of_notMem hz]
      have he : (fun y => simplexRegion.indicator f (z,y)) = fun _ => 0 := by
        funext y
        exact indicator_of_notMem (show (z,y) ∉ simplexRegion from fun h => hz h.1) _
      rw [he, integral_zero]
  simp_rw [hsec]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]

def centeredAffine (p : ℝ × ℝ) : ℝ × ℝ := (centeredZ p.1 p.2, centeredY p.1 p.2)

def centeredRegion : Set (ℝ × ℝ) := centeredAffine ⁻¹' simplexRegion

theorem continuous_centeredAffine : Continuous centeredAffine := by
  unfold centeredAffine centeredY centeredZ
  fun_prop

theorem centeredRegion_closed : IsClosed centeredRegion := simplexRegion_closed.preimage continuous_centeredAffine

private def centeredLinear : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![-1/3, Real.sqrt 3/3; -1/3, -(Real.sqrt 3/3)]).toContinuousLinearMap

private theorem centeredAffine_hasFDerivAt (p : ℝ × ℝ) : HasFDerivAt centeredAffine centeredLinear p := by
  have h : centeredAffine = fun x => centeredLinear x + (1/3,1/3) := by
    funext x
    unfold centeredLinear
    rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
    ext <;> simp [centeredAffine, centeredY, centeredZ] <;> ring
  rw [h]
  exact centeredLinear.hasFDerivAt.add_const _

private theorem centered_det : centeredLinear.det = 2*Real.sqrt 3/9 := by
  unfold centeredLinear
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  ring

private theorem centeredAffine_bijective : Function.Bijective centeredAffine := by
  have hn : Real.sqrt (3:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  constructor
  · intro p q he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    simp only [centeredAffine, centeredY, centeredZ] at h₁ h₂
    have h₃ : Real.sqrt 3*(p.2-q.2) = 0 := by linarith
    exact Prod.ext (by linarith) (sub_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_left hn))
  · rintro ⟨z,y⟩
    refine ⟨(1-3*(z+y)/2, 3*(z-y)/(2*Real.sqrt 3)), ?_⟩
    apply Prod.ext <;> simp only [centeredAffine, centeredY, centeredZ] <;> field_simp [hn] <;> ring

theorem integral_centeredRegion (f : ℝ × ℝ → ℝ) :
    (∫ p in simplexRegion, f p) = (2*Real.sqrt 3/9) * ∫ p in centeredRegion, f (centeredAffine p) := by
  have h : centeredAffine '' centeredRegion = simplexRegion := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro hq
      obtain ⟨p, rfl⟩ := centeredAffine_bijective.2 q
      exact ⟨p, hq, rfl⟩
  rw [← h, integral_image_eq_integral_abs_det_fderiv_smul volume centeredRegion_closed.measurableSet
    (fun p _ => (centeredAffine_hasFDerivAt p).hasFDerivWithinAt) centeredAffine_bijective.1.injOn f]
  simp only [centered_det, abs_of_nonneg (by positivity : 0 ≤ 2*Real.sqrt 3/9), smul_eq_mul,
    MeasureTheory.integral_const_mul]

theorem integral_centered_polar (f : ℝ × ℝ → ℝ) : (∫ p in simplexRegion, f p) =
    (2*Real.sqrt 3/9) * ∫ p in polarCoord.target, p.1 *
      centeredRegion.indicator (f ∘ centeredAffine) (polarCoord.symm p) := by
  rw [integral_centeredRegion, ← integral_indicator centeredRegion_closed.measurableSet,
    ← integral_comp_polarCoord_symm]
  rfl

end TP144.Qu

#print axioms TP144.Qu.integral_simplexRegion
#print axioms TP144.Qu.integral_centeredRegion
#print axioms TP144.Qu.integral_centered_polar
