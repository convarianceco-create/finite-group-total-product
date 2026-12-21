module

public import Proof.WGSpinExteriorTail
public import Proof.WGSpinAzimuthExp

@[expose] public section

/-! Reduce the central disk to two one-dimensional integrals. -/
noncomputable section
namespace TP144.Qu
open MeasureTheory Set intervalIntegral

def centralRadius (Q : ℕ) (u : ℝ) : ℝ := Real.sqrt (u / ((3/2:ℝ)*(Q:ℝ)))

def centralEndpoint (Q : ℕ) : ℝ := (3/8:ℝ)*(Q:ℝ)

def centralJ (Q : ℕ) : ℝ := ∫ u in (0:ℝ)..centralEndpoint Q,
  Real.exp (-u-tailY Q (centralRadius Q u))*azimuthExp (tailX Q (centralRadius Q u))

def centralK (Q : ℕ) : ℝ := ∫ u in (0:ℝ)..centralEndpoint Q,
  Real.exp (-u-tailY Q (centralRadius Q u))*(centralRadius Q u)^3*azimuthExpWeighted (tailX Q (centralRadius Q u))

@[fun_prop] theorem continuous_azimuthExp : Continuous azimuthExp := by
  unfold azimuthExp azimuthAverage
  exact (continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x θ => Real.exp (x*Real.cos (3*θ))) (by unfold Function.uncurry; fun_prop) _ _).div_const _

@[fun_prop] theorem continuous_azimuthExpWeighted : Continuous azimuthExpWeighted := by
  unfold azimuthExpWeighted azimuthAverage
  exact (continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x θ => Real.cos (3*θ)*Real.exp (x*Real.cos (3*θ)))
    (by unfold Function.uncurry; fun_prop) _ _).div_const _

theorem centralRadius_tailU {Q : ℕ} (hQ : 0 < Q) {t : ℝ} (ht : 0 ≤ t) :
    centralRadius Q (tailU Q t) = t := by
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  unfold centralRadius tailU
  rw [mul_div_cancel_left₀ _ (by positivity : (3/2:ℝ)*(Q:ℝ) ≠ 0), Real.sqrt_sq ht]

theorem tailU_centralRadius {Q : ℕ} (hQ : 0 < Q) {u : ℝ} (hu : 0 ≤ u) :
    tailU Q (centralRadius Q u) = u := by
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  unfold centralRadius tailU
  rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity : (3/2:ℝ)*(Q:ℝ) ≠ 0)]

private theorem central_substitution {Q : ℕ} (hQ : 0 < Q) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (0:ℝ)..(1/2), t*f (tailU Q t)) =
      (1/(3*(Q:ℝ)))*(∫ u in (0:ℝ)..centralEndpoint Q, f u) := by
  have hd (t : ℝ) : HasDerivAt (tailU Q) (3*(Q:ℝ)*t) t := by
    have he := ((hasDerivAt_id t).pow 2).const_mul ((3/2:ℝ)*(Q:ℝ))
    convert he using 1
    · funext u
      rfl
    · simp
      ring
  have ht := integral_comp_mul_deriv (a:=0) (b:=1/2) (f:=tailU Q)
    (fun t _ => hd t) (by fun_prop) hf
  rw [show tailU Q 0 = 0 by simp [tailU], show tailU Q (1/2) = centralEndpoint Q by
    unfold tailU centralEndpoint; ring] at ht
  have hh (t : ℝ) : (f ∘ tailU Q) t * (3*(Q:ℝ)*t) = (3*(Q:ℝ))*(t*f (tailU Q t)) := by
    simp only [Function.comp_apply]
    ring
  simp_rw [hh, intervalIntegral.integral_const_mul] at ht
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  rw [← ht, div_mul_eq_mul_div, one_mul, mul_div_cancel_left₀ _ (by positivity : (3:ℝ)*(Q:ℝ) ≠ 0)]

private theorem radialAmplitude_central_nonneg {q t z : ℝ} (hq : 1 ≤ q)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1/2) (hz : -1 ≤ z) : 0 ≤ radialAmplitude q t z := by
  have hqp : 0 < q := by linarith
  have hd : 1/(12*q) ≤ (1:ℝ)/12 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hc : 0 ≤ 3/4+1/(12*q) := by positivity
  have h2 : t^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ ht ht₁ 2
  have h3 : t^3 ≤ (1/2:ℝ)^3 := pow_le_pow_left₀ ht ht₁ 3
  have hneg : -(t^3) ≤ t^3*z := by
    have he := mul_le_mul_of_nonneg_left hz (pow_nonneg ht 3)
    simpa only [mul_neg, mul_one] using he
  have hh := mul_le_mul_of_nonneg_left hneg hc
  have hmul := mul_le_mul (show 3/4+1/(12*q) ≤ (5/6:ℝ) by linarith) h3 (pow_nonneg ht _) (by norm_num)
  unfold radialAmplitude
  linarith [show 0 ≤ 1/(6*q) by positivity,
    show 0 ≤ (11/32+1/(32*q))*t^4 by positivity]

theorem tetraCentral_le_averages (r : ℕ) (hr : 0 < r) :
    let Q := 2*r-1
    let q := 2*(r:ℝ)
    (3*(r:ℝ)/Real.pi)*(∫ p in polarCentral, polarTetraKernel r p) ≤
      (q/(Q:ℝ))*((1+1/(6*q))*centralJ Q + (3/4+1/(12*q))*centralK Q) := by
  dsimp only
  let Q := 2*r-1
  let q := 2*(r:ℝ)
  change _ ≤ (q/(Q:ℝ))*_
  let a := 1+1/(6*q)
  let c := 3/4+1/(12*q)
  let g (t θ : ℝ) := t*Real.exp (-tailU Q t-tailY Q t+tailX Q t*Real.cos (3*θ))*
    (a+c*t^3*Real.cos (3*θ))
  have hQ : 0 < Q := by dsimp [Q]; omega
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  have hq : 1 ≤ q := by dsimp [q]; exact_mod_cast (show 1 ≤ 2*r by omega)
  have hg : Continuous (Function.uncurry g) := by
    unfold Function.uncurry g tailX tailY tailU
    fun_prop
  have hbox : IsCompact (Icc (0:ℝ) (1/2) ×ˢ Icc (-Real.pi) Real.pi) := isCompact_Icc.prod isCompact_Icc
  have hsub : polarCentral ⊆ Icc (0:ℝ) (1/2) ×ˢ Icc (-Real.pi) Real.pi := fun _ hp =>
    ⟨⟨hp.1.1.le,hp.1.2⟩, hp.2.1.le, hp.2.2.le⟩
  have hgi : IntegrableOn (Function.uncurry g) polarCentral := (hg.continuousOn.integrableOn_compact hbox).mono_set hsub
  have hki : IntegrableOn (polarTetraKernel r) polarCentral :=
    ((continuous_polarTetraKernel r).continuousOn.integrableOn_compact hbox).mono_set hsub
  have hle : (∫ p in polarCentral, polarTetraKernel r p) ≤ ∫ p in polarCentral, Function.uncurry g p := by
    apply setIntegral_mono_on hki hgi (measurableSet_Ioc.prod measurableSet_Ioo)
    intro p hp
    let z := Real.cos (3*p.2)
    have hz₀ : -1 ≤ z := Real.neg_one_le_cos _
    have hz₁ : z ≤ 1 := Real.cos_le_one _
    have hL := radialL_central_pow Q hQ hp.1.1.le hp.1.2 hz₀ hz₁
    have hA := radialAmplitude_central hq hp.1.1.le hp.1.2 (z:=z)
    have ha := radialAmplitude_central_nonneg hq hp.1.1.le hp.1.2 hz₀
    calc
      _ ≤ p.1*(Real.exp (-tailU Q p.1-tailY Q p.1+tailX Q p.1*z)*(a+c*p.1^3*z)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hL hA ha (Real.exp_pos _).le) hp.1.1.le
      _ = _ := by unfold g Function.uncurry; ring
  let f (u : ℝ) := Real.exp (-u-tailY Q (centralRadius Q u)) *
    (a*azimuthExp (tailX Q (centralRadius Q u))+
      c*(centralRadius Q u)^3*azimuthExpWeighted (tailX Q (centralRadius Q u)))
  have hf : Continuous f := by unfold f tailX tailY tailU centralRadius; fun_prop
  have hinner {t : ℝ} (ht : 0 ≤ t) :
      (∫ θ in Ioo (-Real.pi) Real.pi, g t θ) = (2*Real.pi)*(t*f (tailU Q t)) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    let u := tailU Q t
    let x := tailX Q t
    let v := tailY Q t
    have eq (θ : ℝ) : g t θ = (t*Real.exp (-u-v)) *
        (a*Real.exp (x*Real.cos (3*θ))+c*t^3*(Real.cos (3*θ)*Real.exp (x*Real.cos (3*θ)))) := by
      unfold g u x v
      rw [Real.exp_add]
      ring
    simp_rw [eq]
    have h₁ : Continuous (fun θ : ℝ => a*Real.exp (x*Real.cos (3*θ))) := by fun_prop
    have h₂ : Continuous (fun θ : ℝ => c*t^3*(Real.cos (3*θ)*Real.exp (x*Real.cos (3*θ)))) := by fun_prop
    rw [intervalIntegral.integral_const_mul, integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    unfold f
    simp only [centralRadius_tailU hQ ht, azimuthExp, azimuthExpWeighted, azimuthAverage]
    dsimp only [u,x,v]
    field_simp [Real.pi_ne_zero]
  have houter : (∫ p in polarCentral, Function.uncurry g p) =
      (2*Real.pi)*(∫ t in (0:ℝ)..(1/2), t*f (tailU Q t)) := by
    have hi' : Integrable (Function.uncurry g)
        ((volume.restrict (Ioc (0:ℝ) (1/2))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
      rw [Measure.prod_restrict]
      exact hgi
    change (∫ p in polarCentral, Function.uncurry g p ∂(volume.prod volume)) = _
    rw [polarCentral, ← Measure.prod_restrict, integral_prod _ hi', ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    exact hinner ht.1.le
  have hsum : (∫ u in (0:ℝ)..centralEndpoint Q, f u) = a*centralJ Q+c*centralK Q := by
    have he (u : ℝ) : f u = a*(Real.exp (-u-tailY Q (centralRadius Q u))*azimuthExp (tailX Q (centralRadius Q u))) +
        c*(Real.exp (-u-tailY Q (centralRadius Q u))*(centralRadius Q u)^3*
          azimuthExpWeighted (tailX Q (centralRadius Q u))) := by unfold f; ring
    have h₁ : Continuous (fun u : ℝ => a*(Real.exp (-u-tailY Q (centralRadius Q u))*
        azimuthExp (tailX Q (centralRadius Q u)))) := by unfold tailX tailY tailU centralRadius; fun_prop
    have h₂ : Continuous (fun u : ℝ => c*(Real.exp (-u-tailY Q (centralRadius Q u))*(centralRadius Q u)^3*
        azimuthExpWeighted (tailX Q (centralRadius Q u)))) := by unfold tailX tailY tailU centralRadius; fun_prop
    simp_rw [he]
    rw [integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_
  rw [houter, central_substitution hQ f hf, hsum]
  unfold q a c
  field_simp [Real.pi_ne_zero, hQ'.ne']
  ring

end TP144.Qu

#print axioms TP144.Qu.tetraCentral_le_averages
