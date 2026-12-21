module

public import Proof.WGSpinCentralQuadratic
public import Proof.WGSpinRemainderIntegral

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The integrated fourth-order remainder on the central disk. -/
noncomputable section
namespace TP144.Qu
open MeasureTheory Set intervalIntegral

private def remainderMajorant (u v : ℝ) : ℝ := (1-v)^3 *
  (u^6*Real.exp (-((14/15:ℝ)*u)) + u^6*Real.exp (-((14/15-(13/32:ℝ)*v)*u)))

private theorem continuous_remainderMajorant : Continuous (Function.uncurry remainderMajorant) := by
  unfold Function.uncurry remainderMajorant
  fun_prop

private theorem centralRemainder_pointwise {Q : ℕ} (hQ : 80 ≤ Q) {u : ℝ}
    (hu : u ∈ Icc 0 (centralEndpoint Q)) :
    Real.exp (-u-tailY Q (centralRadius Q u))*(tailX Q (centralRadius Q u)^4/32)*
      azimuthRemainder (tailX Q (centralRadius Q u)) ≤
    (1/(72*(Q:ℝ)^2)) * ∫ v in (0:ℝ)..1, remainderMajorant u v := by
  let t := centralRadius Q u
  let x := tailX Q t
  let y := tailY Q t
  let c := 1/(72*(Q:ℝ)^2)
  have hQ₀ : 0 < Q := by omega
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ₀
  have h80 : (80:ℝ) ≤ Q := by exact_mod_cast hQ
  have hu₀ := hu.1
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht₁ : t ≤ 1/2 := centralRadius_le_half hQ₀ hu.2
  have hy : 0 ≤ y := by unfold y tailY tailU; positivity
  have htu : tailU Q t = u := tailU_centralRadius hQ₀ hu₀
  have hxy : x-y ≤ (13/32:ℝ)*u := by
    have h := tailX_sub_tailY Q ht₁
    rwa [htu] at h
  have ht₂ : t^2 = u/((3/2:ℝ)*(Q:ℝ)) := Real.sq_sqrt (by positivity)
  have hp : x^4/32 ≤ c*u^6*Real.exp (u/15) := by
    have h1 : 1+4*u/(3*(Q:ℝ)) ≤ Real.exp (4*u/(3*(Q:ℝ))) := by
      simpa only [add_comm] using Real.add_one_le_exp (4*u/(3*(Q:ℝ)))
    have h2 : (1+4*u/(3*(Q:ℝ)))^4 ≤ Real.exp (u/15) := by
      refine (pow_le_pow_left₀ (by positivity) h1 4).trans ?_
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hdiv : (16:ℝ)/(3*(Q:ℝ)) ≤ 1/15 := (div_le_iff₀ (by positivity : 0 < (3:ℝ)*(Q:ℝ))).mpr (by linarith)
      convert mul_le_mul_of_nonneg_right hdiv hu₀ using 1 <;> ring
    calc
      _ = c*u^6*(1+4*u/(3*(Q:ℝ)))^4 := by
        unfold x tailX c
        rw [htu, mul_pow, mul_pow, pow_mul t 2 2, ht₂]
        field_simp [hq.ne']
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hf : Continuous (fun v : ℝ => (Real.exp (-u-y)*(x^4/32))*((1-v)^3*(1+Real.exp (v*x)))) := by fun_prop
  have hg : Continuous (fun v : ℝ => c*remainderMajorant u v) := by unfold remainderMajorant; fun_prop
  change Real.exp (-u-y)*(x^4/32)*azimuthRemainder x ≤ c * _
  rw [azimuthRemainder, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply integral_mono_on zero_le_one (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  intro v hv
  have he : Real.exp (-u-y)*(1+Real.exp (v*x)) ≤
      Real.exp (-u)+Real.exp (-((1-(13/32:ℝ)*v)*u)) := by
    rw [mul_add, mul_one, ← Real.exp_add]
    apply add_le_add (Real.exp_le_exp.mpr (by linarith))
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hxy hv.1, mul_nonneg hy (sub_nonneg.mpr hv.2)]
  have h₁ : Real.exp (u/15)*Real.exp (-u) = Real.exp (-((14/15:ℝ)*u)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h₂ : Real.exp (u/15)*Real.exp (-((1-(13/32:ℝ)*v)*u)) =
      Real.exp (-((14/15-(13/32:ℝ)*v)*u)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = (1-v)^3*((x^4/32)*(Real.exp (-u-y)*(1+Real.exp (v*x)))) := by ring
    _ ≤ (1-v)^3*((c*u^6*Real.exp (u/15))*(Real.exp (-u)+Real.exp (-((1-(13/32:ℝ)*v)*u)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hp he (by positivity) (by positivity)) (pow_nonneg (sub_nonneg.mpr hv.2) _)
    _ = _ := by unfold remainderMajorant; rw [← h₁, ← h₂]; ring

private def remainderWeight (v : ℝ) : ℝ := (1-v)^3+(1-v)^3/(1-(4/9:ℝ)*v)^7

private theorem remainderWeight_integral : (∫ v in (0:ℝ)..1, remainderWeight v) = 1/4+1533/2500 := by
  have h₁ : (∫ v in (0:ℝ)..1, (1-v)^3) = 1/4 := by
    have h := mul_integral_comp_sub_mul (f:=fun u => u^3) (a:=0) (b:=1) (c:=1) (d:=1)
    norm_num [integral_pow] at h
    exact h
  have hi₁ : Continuous (fun v : ℝ => (1-v)^3) := by fun_prop
  have hi₂ : ContinuousOn (fun v : ℝ => (1-v)^3/(1-(4/9:ℝ)*v)^7) (Icc 0 1) := by
    refine hi₁.continuousOn.div (by fun_prop) ?_
    intro v hv
    exact pow_ne_zero _ (by linarith [hv.2])
  unfold remainderWeight
  rw [integral_add (hi₁.intervalIntegrable _ _)
    ((show ContinuousOn _ (uIcc (0:ℝ) 1) by simpa only [uIcc_of_le zero_le_one] using hi₂).intervalIntegrable),
    h₁, central_remainder_rational_integral]

private theorem remainderMajorant_inner {b v : ℝ} (hb : 0 ≤ b) (hv : v ∈ Icc (0:ℝ) 1) :
    (∫ u in (0:ℝ)..b, remainderMajorant u v) ≤ (720*(15/14:ℝ)^7)*remainderWeight v := by
  have h14 : (0:ℝ) < 14/15 := by norm_num
  have ha : 0 < 14/15-(13/32:ℝ)*v := by linarith [hv.2]
  have hd : 0 < 1-(4/9:ℝ)*v := by linarith [hv.2]
  have hr : (14/15:ℝ)*(1-(4/9:ℝ)*v) ≤ 14/15-(13/32:ℝ)*v := by linarith [hv.1]
  have h₁ := truncated_exponential_moment 6 h14 hb
  have h₂ := truncated_exponential_moment 6 ha hb
  have hs : (720:ℝ)/(14/15-(13/32:ℝ)*v)^7 ≤ (720*(15/14:ℝ)^7)/(1-(4/9:ℝ)*v)^7 := by
    calc
      _ ≤ (720:ℝ)/((14/15:ℝ)*(1-(4/9:ℝ)*v))^7 := div_le_div_of_nonneg_left (by norm_num)
        (pow_pos (mul_pos h14 hd) _) (pow_le_pow_left₀ (mul_nonneg h14.le hd.le) hr _)
      _ = _ := by rw [mul_pow]; field_simp [hd.ne']
  unfold remainderMajorant remainderWeight
  rw [intervalIntegral.integral_const_mul, integral_add
    ((by fun_prop : Continuous fun u : ℝ => u^6*Real.exp (-((14/15:ℝ)*u))).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun u : ℝ => u^6*Real.exp (-((14/15-(13/32:ℝ)*v)*u))).intervalIntegrable _ _)]
  have hf : ((6:ℕ).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hf] at h₁ h₂
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ (h₂.trans hs)) (pow_nonneg (sub_nonneg.mpr hv.2) _)).trans_eq ?_
  ring

private theorem remainderMajorant_total {b : ℝ} (hb : 0 ≤ b) :
    (∫ u in (0:ℝ)..b, ∫ v in (0:ℝ)..1, remainderMajorant u v) ≤ (720*(15/14:ℝ)^7)*(1/4+1533/2500) := by
  have hc : IsCompact (Icc (0:ℝ) b ×ˢ Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hi : Integrable (Function.uncurry remainderMajorant)
      ((volume.restrict (Ioc (0:ℝ) b)).prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (continuous_remainderMajorant.continuousOn.integrableOn_compact hc).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hswap : (∫ u in (0:ℝ)..b, ∫ v in (0:ℝ)..1, remainderMajorant u v) =
      ∫ v in (0:ℝ)..1, ∫ u in (0:ℝ)..b, remainderMajorant u v := by
    simp only [intervalIntegral.integral_of_le hb, intervalIntegral.integral_of_le zero_le_one]
    exact integral_integral_swap hi
  have hf : Continuous (fun v : ℝ => ∫ u in (0:ℝ)..b, remainderMajorant u v) :=
    continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun v u => remainderMajorant u v) (continuous_remainderMajorant.comp continuous_swap) _ _
  have hd : ContinuousOn remainderWeight (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    unfold remainderWeight
    have h : Continuous (fun v : ℝ => (1-v)^3) := by fun_prop
    refine h.continuousOn.add (h.continuousOn.div (by fun_prop) ?_)
    intro v hv
    exact pow_ne_zero _ (by linarith [hv.2])
  have hh := integral_mono_on (μ:=volume) zero_le_one (hf.intervalIntegrable _ _)
    ((hd.const_mul (720*(15/14:ℝ)^7)).intervalIntegrable) (fun v hv => remainderMajorant_inner hb hv)
  rw [intervalIntegral.integral_const_mul,remainderWeight_integral] at hh
  exact hswap.le.trans hh

theorem centralRemainder_le {Q : ℕ} (hQ : 80 ≤ Q) : centralRemainder Q ≤ 15/(Q:ℝ)^2 := by
  have hb : 0 ≤ centralEndpoint Q := by unfold centralEndpoint; positivity
  have hf : Continuous (fun u : ℝ => Real.exp (-u-tailY Q (centralRadius Q u))*(tailX Q (centralRadius Q u)^4/32)*
      azimuthRemainder (tailX Q (centralRadius Q u))) := by
    unfold centralRadius tailY tailX tailU
    fun_prop
  have hg : Continuous (fun u : ℝ => ∫ v in (0:ℝ)..1, remainderMajorant u v) :=
    continuous_parametric_intervalIntegral_of_continuous' continuous_remainderMajorant _ _
  let c := 1/(72*(Q:ℝ)^2)
  have h := integral_mono_on (μ:=volume) hb (hf.intervalIntegrable _ _) ((hg.const_mul c).intervalIntegrable _ _)
    (fun u hu => centralRemainder_pointwise hQ hu)
  rw [intervalIntegral.integral_const_mul] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (remainderMajorant_total hb) (by unfold c; positivity)).trans ?_)
  calc
    _ = ((720/72:ℝ)*(15/14:ℝ)^7*(1/4+1533/2500))/(Q:ℝ)^2 := by unfold c; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

end TP144.Qu

#print axioms TP144.Qu.centralRemainder_le
