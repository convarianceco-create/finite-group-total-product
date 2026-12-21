module

public import Proof.WGSpinCentralTail
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

/-! The weighted central integral and the exponential moments used for its bound. -/
noncomputable section
namespace TP144.Qu
open MeasureTheory Set intervalIntegral

theorem integrableOn_exponential_moment (k : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ => u^k*Real.exp (-(a*u))) (Ioi 0) := by
  have hk : -1 < (k:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  simpa only [Real.rpow_one, Real.rpow_natCast, neg_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) hk one_pos ha)

theorem integral_exponential_moment (k : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ u in Ioi (0:ℝ), u^k*Real.exp (-(a*u))) = (k.factorial : ℝ)/a^(k+1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(k:ℝ)+1) (by positivity) ha
  rw [add_sub_cancel_right] at h
  simp_rw [Real.rpow_natCast] at h
  rw [← Nat.cast_succ, Real.rpow_natCast] at h
  rw [Nat.cast_succ, Real.Gamma_nat_eq_factorial, div_pow, one_pow, mul_comm, mul_one_div] at h
  exact h

theorem truncated_exponential_moment (k : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (∫ u in (0:ℝ)..b, u^k*Real.exp (-(a*u))) ≤ (k.factorial : ℝ)/a^(k+1) := by
  rw [intervalIntegral.integral_of_le hb, ← integral_exponential_moment k ha]
  apply setIntegral_mono_set (integrableOn_exponential_moment k ha) _ (Ioc_subset_Ioi_self.eventuallySubset)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact mul_nonneg (pow_nonneg hu.le _) (Real.exp_pos _).le

theorem centralRadius_le_half {Q : ℕ} (hQ : 0 < Q) {u : ℝ} (hu : u ≤ centralEndpoint Q) :
    centralRadius Q u ≤ 1/2 := by
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  have hh : u / ((3/2:ℝ)*(Q:ℝ)) ≤ (1/2:ℝ)^2 := by
    apply (div_le_iff₀ (by positivity : 0 < (3/2:ℝ)*(Q:ℝ))).mpr
    unfold centralEndpoint at hu
    linarith
  exact (Real.sqrt_le_sqrt hh).trans_eq (Real.sqrt_sq (by norm_num))

private theorem centralK_integrand_le {Q : ℕ} (hQ : 0 < Q) {u : ℝ} (hu : u ∈ Icc 0 (centralEndpoint Q)) :
    Real.exp (-u-tailY Q (centralRadius Q u))*(centralRadius Q u)^3*azimuthExpWeighted (tailX Q (centralRadius Q u)) ≤
      (1/(6*(Q:ℝ)^2)) * (u^3*Real.exp (-((1:ℝ)*u))+u^3*Real.exp (-((19/32:ℝ)*u))) := by
  let t := centralRadius Q u
  let x := tailX Q t
  let y := tailY Q t
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  have hu₀ := hu.1
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht₁ : t ≤ 1/2 := centralRadius_le_half hQ hu.2
  have hx : 0 ≤ x := by unfold x tailX tailU; positivity
  have hy : 0 ≤ y := by unfold y tailY tailU; positivity
  have htu : tailU Q t = u := tailU_centralRadius hQ hu.1
  have hxy : x-y ≤ (13/32:ℝ)*u := by
    have h := tailX_sub_tailY Q ht₁
    rwa [htu] at h
  have hs : t^2 = u/((3/2:ℝ)*(Q:ℝ)) := Real.sq_sqrt (by positivity)
  have hd : t^3*(x/2) ≤ u^3/(3*(Q:ℝ)^2) := by
    calc
      _ = (u/2*t^4)*(1+2*t^2) := by unfold x tailX; rw [htu]; ring
      _ ≤ (u/2*t^4)*(3/2) := mul_le_mul_of_nonneg_left
        (by nlinarith [pow_le_pow_left₀ ht ht₁ 2]) (by positivity)
      _ = _ := by rw [pow_mul t 2 2, hs]; field_simp [hq.ne']
  have he : Real.exp (-y)*Real.cosh x ≤ (1+Real.exp ((13/32:ℝ)*u))/2 := by
    rw [Real.cosh_eq, ← mul_div_assoc, mul_add, ← Real.exp_add, ← Real.exp_add]
    have hx' : -y+x ≤ (13/32:ℝ)*u := by linarith
    have hy' : -y+-x ≤ 0 := by linarith
    linarith [Real.exp_le_exp.mpr hx', Real.exp_le_one_iff.mpr hy']
  change Real.exp (-u-y)*t^3*azimuthExpWeighted x ≤ _
  calc
    _ ≤ Real.exp (-u-y)*t^3*((x/2)*Real.cosh x) :=
      mul_le_mul_of_nonneg_left (azimuthExpWeighted_le hx) (by positivity)
    _ = Real.exp (-u)*((t^3*(x/2))*(Real.exp (-y)*Real.cosh x)) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring
    _ ≤ Real.exp (-u)*(u^3/(3*(Q:ℝ)^2)*((1+Real.exp ((13/32:ℝ)*u))/2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hd he (by positivity) (by positivity)) (Real.exp_pos _).le
    _ = _ := by
      have hex : Real.exp (-u)*Real.exp ((13/32:ℝ)*u) = Real.exp (-((19/32:ℝ)*u)) := by
        rw [← Real.exp_add, show -u+(13/32:ℝ)*u = -((19/32:ℝ)*u) by ring]
      rw [one_mul, ← hex]
      ring

theorem centralK_le {Q : ℕ} (hQ : 0 < Q) : centralK Q ≤ (1+(32/19:ℝ)^4)/(Q:ℝ)^2 := by
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  have hb : 0 ≤ centralEndpoint Q := by unfold centralEndpoint; positivity
  unfold centralK
  let c := 1/(6*(Q:ℝ)^2)
  have hf : Continuous (fun u : ℝ => Real.exp (-u-tailY Q (centralRadius Q u))*
      (centralRadius Q u)^3*azimuthExpWeighted (tailX Q (centralRadius Q u))) := by
    unfold centralRadius tailY tailX tailU
    fun_prop
  have hg : Continuous (fun u : ℝ => c*(u^3*Real.exp (-((1:ℝ)*u))+u^3*Real.exp (-((19/32:ℝ)*u)))) := by
    fun_prop
  have h := integral_mono_on (μ:=volume) hb (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    (fun u hu => centralK_integrand_le hQ hu)
  rw [intervalIntegral.integral_const_mul, integral_add
    ((by fun_prop : Continuous fun u : ℝ => u^3*Real.exp (-((1:ℝ)*u))).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun u : ℝ => u^3*Real.exp (-((19/32:ℝ)*u))).intervalIntegrable _ _)] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (truncated_exponential_moment 3 one_pos hb)
    (truncated_exponential_moment 3 (by norm_num : (0:ℝ) < 19/32) hb)) (by positivity : 0 ≤ c)).trans_eq ?_)
  unfold c
  norm_num [Nat.factorial]
  ring

theorem centralK_weighted_le {Q : ℕ} (hQ : 0 < Q) {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 19/25) :
    c*centralK Q ≤ 7/(Q:ℝ)^2 := by
  have h' := (mul_le_mul_of_nonneg_left (centralK_le hQ) hc).trans
    (mul_le_mul_of_nonneg_right hc₁ (by positivity : 0 ≤ (1+(32/19:ℝ)^4)/(Q:ℝ)^2))
  refine h'.trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

end TP144.Qu

#print axioms TP144.Qu.integral_exponential_moment
#print axioms TP144.Qu.centralK_le
#print axioms TP144.Qu.centralK_weighted_le
