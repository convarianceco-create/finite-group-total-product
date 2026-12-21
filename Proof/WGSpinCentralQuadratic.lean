module

public import Proof.WGSpinCentralWeighted

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The constant, quadratic and cubic terms in the central integral. -/
noncomputable section
namespace TP144.Qu
open MeasureTheory Set intervalIntegral Finset

def centralRemainder (Q : ℕ) : ℝ := ∫ u in (0:ℝ)..centralEndpoint Q,
  Real.exp (-u-tailY Q (centralRadius Q u))*(tailX Q (centralRadius Q u)^4/32)*
    azimuthRemainder (tailX Q (centralRadius Q u))

@[fun_prop] theorem continuous_azimuthRemainder : Continuous azimuthRemainder := by
  unfold azimuthRemainder
  exact continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun x v => (1-v)^3*(1+Real.exp (v*x))) (by unfold Function.uncurry; fun_prop) _ _

private theorem exp_neg_le_quadratic {y : ℝ} (hy : 0 ≤ y) : Real.exp (-y) ≤ 1-y+y^2/2 := by
  let f (t : ℝ) := 1-t+t^2/2-Real.exp (-t)
  have hd (t : ℝ) : HasDerivAt f (-1+t+Real.exp (-t)) t := by
    have h := (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).add
      (((hasDerivAt_id t).pow 2).div_const 2)).sub (((hasDerivAt_id t).neg).exp)
    convert h using 1
    · funext x
      rfl
    · simp
  have hm : MonotoneOn f (Icc 0 y) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun t => -1+t+Real.exp (-t)) (convex_Icc _ _)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).hasDerivWithinAt
    · intro t _
      linarith [Real.add_one_le_exp (-t)]
  have he : f 0 ≤ f y := hm ⟨le_rfl,hy⟩ ⟨hy,le_rfl⟩ hy
  dsimp [f] at he
  norm_num at he
  linarith

private def centralPolynomial (Q u : ℝ) : ℝ :=
  let Y := 11*u^2/(12*Q)
  let B := u^3/(6*Q)
  (1-Y+Y^2/2)*(1+B)+B*(8*u/(3*Q)+16*u^2/(9*Q^2))

private theorem centralPolynomial_nonneg {Q u : ℝ} (hQ : 0 < Q) (hu : 0 ≤ u) :
    0 ≤ centralPolynomial Q u := by
  unfold centralPolynomial
  exact add_nonneg (mul_nonneg (by nlinarith [sq_nonneg (11*u^2/(12*Q)-1)]) (by positivity)) (by positivity)

private def centralCoefficient (Q : ℝ) : ℕ → ℝ
  | 0 => 1
  | 2 => -11/(12*Q)
  | 3 => 1/(6*Q)
  | 4 => 83/(96*Q^2)
  | 5 => -11/(72*Q^2)+8/(27*Q^3)
  | 7 => 121/(1728*Q^3)
  | _ => 0

private theorem centralPolynomial_expansion (Q u : ℝ) (hQ : Q ≠ 0) :
    Real.exp (-u)*centralPolynomial Q u =
      ∑ k ∈ range 8, centralCoefficient Q k*(u^k*Real.exp (-((1:ℝ)*u))) := by
  norm_num [sum_range_succ, centralCoefficient, centralPolynomial]
  field_simp [hQ]
  ring

private theorem integral_centralPolynomial {Q : ℝ} (hQ : 0 < Q) :
    (∫ u in Ioi (0:ℝ), Real.exp (-u)*centralPolynomial Q u) =
      1-5/(6*Q)+29/(12*Q^2)+13985/(36*Q^3) := by
  simp_rw [centralPolynomial_expansion _ _ hQ.ne']
  rw [MeasureTheory.integral_finsetSum _ (fun k _ => (integrableOn_exponential_moment k one_pos).const_mul _)]
  simp_rw [MeasureTheory.integral_const_mul, integral_exponential_moment _ one_pos]
  norm_num [sum_range_succ, centralCoefficient, Nat.factorial]
  field_simp [hQ.ne']
  ring

private theorem centralJ_integrand_le {Q : ℕ} (hQ : 0 < Q) {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u-tailY Q (centralRadius Q u))*azimuthExp (tailX Q (centralRadius Q u)) ≤
      Real.exp (-u)*centralPolynomial (Q:ℝ) u+
        Real.exp (-u-tailY Q (centralRadius Q u))*(tailX Q (centralRadius Q u)^4/32)*
          azimuthRemainder (tailX Q (centralRadius Q u)) := by
  let t := centralRadius Q u
  let x := tailX Q t
  let y := tailY Q t
  let B := u^3/(6*(Q:ℝ))
  let D := 8*u/(3*(Q:ℝ))+16*u^2/(9*(Q:ℝ)^2)
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hx : 0 ≤ x := by unfold x tailX tailU; positivity
  have hy : 0 ≤ y := by unfold y tailY tailU; positivity
  have htu : tailU Q t = u := tailU_centralRadius hQ hu
  have hs : t^2 = u/((3/2:ℝ)*(Q:ℝ)) := Real.sq_sqrt (by positivity)
  have hy' : y = 11*u^2/(12*(Q:ℝ)) := by unfold y tailY; rw [htu,hs]; ring
  have hx' : x^2/4 = B+B*D := by
    unfold x tailX B D
    rw [htu, mul_pow, mul_pow, hs]
    field_simp [hq.ne']
    ring
  have hb : 0 ≤ B := by unfold B; positivity
  have hd : 0 ≤ D := by unfold D; positivity
  have hE := exp_neg_le_quadratic hy
  have hE' := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)
  have hmain : Real.exp (-y)*(1+x^2/4) ≤ centralPolynomial (Q:ℝ) u := by
    rw [hx', ← add_assoc, mul_add]
    refine (add_le_add (mul_le_mul_of_nonneg_right hE (by positivity))
      (mul_le_mul_of_nonneg_right hE' (mul_nonneg hb hd))).trans_eq ?_
    unfold centralPolynomial B D
    rw [hy', one_mul]
  change Real.exp (-u-y)*azimuthExp x ≤ _ + Real.exp (-u-y)*(x^4/32)*azimuthRemainder x
  refine (mul_le_mul_of_nonneg_left (azimuthExp_le_quartic hx) (Real.exp_pos _).le).trans ?_
  rw [mul_add, ← mul_assoc _ (x^4/32), sub_eq_add_neg, Real.exp_add, mul_assoc (Real.exp (-u))]
  exact add_le_add (mul_le_mul_of_nonneg_left hmain (Real.exp_pos _).le) le_rfl

theorem centralJ_le_remainder {Q : ℕ} (hQ : 80 ≤ Q) :
    centralJ Q ≤ 1-5/(6*(Q:ℝ))+8/(Q:ℝ)^2+centralRemainder Q := by
  have hq₀ : 0 < Q := by omega
  have hq : (0:ℝ) < Q := by exact_mod_cast hq₀
  have h80 : (80:ℝ) ≤ Q := by exact_mod_cast hQ
  have hb : 0 ≤ centralEndpoint Q := by unfold centralEndpoint; positivity
  have hf : Continuous (fun u : ℝ => Real.exp (-u-tailY Q (centralRadius Q u))*azimuthExp (tailX Q (centralRadius Q u))) := by
    unfold centralRadius tailX tailY tailU
    fun_prop
  have hp : Continuous (fun u : ℝ => Real.exp (-u)*centralPolynomial (Q:ℝ) u) := by unfold centralPolynomial; fun_prop
  have hr : Continuous (fun u : ℝ => Real.exp (-u-tailY Q (centralRadius Q u))*(tailX Q (centralRadius Q u)^4/32)*
      azimuthRemainder (tailX Q (centralRadius Q u))) := by
    unfold centralRadius tailX tailY tailU
    fun_prop
  have h := integral_mono_on (μ:=volume) hb (hf.intervalIntegrable _ _) ((hp.add hr).intervalIntegrable _ _)
    (fun u hu => centralJ_integrand_le hq₀ hu.1)
  simp only [Pi.add_apply] at h
  rw [integral_add (hp.intervalIntegrable _ _) (hr.intervalIntegrable _ _)] at h
  refine h.trans (add_le_add ?_ le_rfl)
  rw [intervalIntegral.integral_of_le hb]
  have hi : IntegrableOn (fun u : ℝ => Real.exp (-u)*centralPolynomial (Q:ℝ) u) (Ioi 0) := by
    simp_rw [centralPolynomial_expansion _ _ hq.ne']
    exact integrable_finsetSum _ (fun k _ => (integrableOn_exponential_moment k one_pos).const_mul _)
  have ht := setIntegral_mono_set (s:=Ioc (0:ℝ) (centralEndpoint Q)) hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_nonneg (Real.exp_pos _).le (centralPolynomial_nonneg hq hu.le)) Ioc_subset_Ioi_self.eventuallySubset
  refine ht.trans ?_
  rw [integral_centralPolynomial hq]
  have hterm : (13985/36:ℝ)/(Q:ℝ) ≤ (13985/36:ℝ)/80 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) h80
  have hterm' := div_le_div_of_nonneg_right (show (29/12:ℝ)+(13985/36:ℝ)/(Q:ℝ) ≤ 8 by linarith) (sq_nonneg (Q:ℝ))
  have he : (29:ℝ)/(12*(Q:ℝ)^2)+13985/(36*(Q:ℝ)^3) =
      ((29/12:ℝ)+(13985/36:ℝ)/(Q:ℝ))/(Q:ℝ)^2 := by field_simp [hq.ne']
  linarith

end TP144.Qu

#print axioms TP144.Qu.centralJ_le_remainder
