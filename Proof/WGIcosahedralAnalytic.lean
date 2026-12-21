module

public import Proof.WGIcosahedralSpecialize
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The pointwise icosahedral trace bound, including the derivative correction. -/
noncomputable section
namespace TP144.Qu.Icosahedral

open MvPolynomial Octahedral HalfTurn

private def Good (p : Polynomial ℝ) (d : ℕ) : Prop :=
  0 ≤ p.eval 1 ∧ 0 ≤ p.derivative.eval 1 ∧ p.derivative.eval 1 ≤ (d : ℝ)*p.eval 1

private theorem good_linear (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Good (Polynomial.C a * Polynomial.X + Polynomial.C b) 1 := by
  unfold Good
  simp only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_mul,
    Polynomial.derivative_add,Polynomial.derivative_mul,Polynomial.derivative_C,
    Polynomial.derivative_X,zero_mul,mul_one,zero_add,add_zero,Nat.cast_one,one_mul]
  exact ⟨by linarith,ha,by linarith⟩

private theorem good_const (a : ℝ) (ha : 0 ≤ a) : Good (Polynomial.C a) 0 := by
  simp [Good,ha]

private theorem good_mul {p q : Polynomial ℝ} {d e : ℕ} (hp : Good p d) (hq : Good q e) :
    Good (p*q) (d+e) := by
  obtain ⟨ha,hb,hc⟩ := hp
  obtain ⟨hd,he,hf⟩ := hq
  unfold Good
  simp only [Polynomial.eval_mul,Polynomial.derivative_mul,Polynomial.eval_add,Nat.cast_add]
  exact ⟨mul_nonneg ha hd,add_nonneg (mul_nonneg hb hd) (mul_nonneg ha he),by
    nlinarith only [mul_le_mul_of_nonneg_right hc hd,mul_le_mul_of_nonneg_left hf ha]⟩

private theorem good_pow {p : Polynomial ℝ} {d : ℕ} (hp : Good p d) (r : ℕ) : Good (p^r) (d*r) := by
  induction r with
  | zero => simp [Good]
  | succ r ih => simpa only [pow_succ,Nat.mul_succ] using good_mul ih hp

private theorem good_cubic (x y z : ℝ) : Good (realCubic x y z) 4 := by
  have h (b : ℝ) : Good (Polynomial.X + Polynomial.C (b^2)) 1 := by
    simpa using good_linear 1 (b^2) (by norm_num) (sq_nonneg b)
  have h₀ := good_const ((1/2 : ℝ)^8) (by positivity)
  unfold realCubic cubicAngle
  simpa only [← Polynomial.C_add,← Polynomial.C_sub,← Polynomial.C_pow] using good_mul h₀
    (good_mul (good_mul (good_mul (h (Real.sqrt x+Real.sqrt y+Real.sqrt z))
      (h (Real.sqrt x+Real.sqrt y-Real.sqrt z))) (h (Real.sqrt x-Real.sqrt y+Real.sqrt z)))
      (h (Real.sqrt x-Real.sqrt y-Real.sqrt z)))

private theorem good_orbit (a b c x y z : ℝ) (ha : 0 ≤ a) : Good (realOrbit a b c x y z) 6 := by
  have h (x y : ℝ) : Good (realPair a b c x y) 2 :=
    good_mul (good_linear a _ ha (sq_nonneg _)) (good_linear a _ ha (sq_nonneg _))
  exact good_mul (good_mul (h x z) (h y x)) (h z y)

private theorem good_icosahedral (r : ℕ) (x y z : ℝ) : Good (realIcosahedral r x y z) (45*r) := by
  have hX : Good Polynomial.X 1 := by simpa using good_linear 1 0 (by norm_num) le_rfl
  unfold realIcosahedral
  exact good_pow (good_mul (good_mul (good_mul (good_mul hX (good_pow (good_cubic x y z) 2))
    (good_pow (good_orbit (1/4) _ _ x y z (by norm_num)) 2))
    (good_pow (good_orbit _ _ _ x y z highWeight_nonneg) 2))
    (good_pow (good_orbit _ _ _ x y z lowWeight_nonneg) 2)) r

private theorem root_pow (t : ℝ) (ht : 0 ≤ t) {n : ℕ} (hn : n ≠ 0) :
    (t ^ (1/(n:ℝ)))^n = t := by
  rw [← Real.rpow_natCast,← Real.rpow_mul ht,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn),Real.rpow_one]

private theorem amgm_three (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a*b*c ≤ ((a+b+c)/3)^3 := by
  have h := Real.geom_mean_le_arith_mean3_weighted (w₁ := 1/3) (w₂ := 1/3) (w₃ := 1/3)
    (by norm_num) (by norm_num) (by norm_num) ha hb hc (by norm_num)
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ a^(1/3:ℝ)*b^(1/3:ℝ)*c^(1/3:ℝ)) h 3
  have hh₃ (v : ℝ) (hv : 0 ≤ v) : (v^(1/3:ℝ))^3 = v := by
    simpa only [Nat.cast_ofNat] using root_pow v hv (n := 3) (by decide)
  rw [mul_pow,mul_pow,hh₃ a ha,hh₃ b hb,hh₃ c hc] at hh
  convert hh using 1
  ring

private theorem amgm_four (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a*b*c*d ≤ ((a+b+c+d)/4)^4 := by
  have h := Real.geom_mean_le_arith_mean4_weighted (w₁ := 1/4) (w₂ := 1/4) (w₃ := 1/4) (w₄ := 1/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha hb hc hd (by norm_num)
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ a^(1/4:ℝ)*b^(1/4:ℝ)*c^(1/4:ℝ)*d^(1/4:ℝ)) h 4
  have hh₄ (v : ℝ) (hv : 0 ≤ v) : (v^(1/4:ℝ))^4 = v := by
    simpa only [Nat.cast_ofNat] using root_pow v hv (n := 4) (by decide)
  rw [mul_pow,mul_pow,mul_pow,hh₄ a ha,hh₄ b hb,hh₄ c hc,hh₄ d hd] at hh
  convert hh using 1
  ring

private theorem cubic_bound (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x+y+z = 1) : (realCubic x y z).eval 1 ≤ (1/2)^4 := by
  let a := Real.sqrt x
  let b := Real.sqrt y
  let c := Real.sqrt z
  have hsq : a^2+b^2+c^2 = 1 := by
    unfold a b c
    rwa [Real.sq_sqrt hx,Real.sq_sqrt hy,Real.sq_sqrt hz]
  have h := amgm_four (1+(a+b+c)^2) (1+(a+b-c)^2) (1+(a-b+c)^2) (1+(a-b-c)^2)
    (by positivity) (by positivity) (by positivity) (by positivity)
  have hh : (1+(a+b+c)^2+(1+(a+b-c)^2)+(1+(a-b+c)^2)+(1+(a-b-c)^2))/4 = 2 := by
    nlinarith only [hsq]
  rw [hh] at h
  simp only [realCubic,cubicAngle,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_sub,
    Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_pow]
  change (1/2:ℝ)^8 * ((1+(a+b+c)^2)*(1+(a+b-c)^2)*(1+(a-b+c)^2)*(1+(a-b-c)^2)) ≤ _
  linarith

private theorem pair_bound (a b c x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b*x) (hc : 0 ≤ c*y) :
    0 ≤ (realPair a b c x y).eval 1 ∧
      (realPair a b c x y).eval 1 ≤ (a+b*x+c*y)^2 := by
  let u := Real.sqrt (b*x)
  let v := Real.sqrt (c*y)
  have hu : u^2 = b*x := Real.sq_sqrt hb
  have hv : v^2 = c*y := Real.sq_sqrt hc
  simp only [realPair,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X,mul_one]
  change 0 ≤ (a+(u+v)^2)*(a+(u-v)^2) ∧ _ ≤ _
  refine ⟨mul_nonneg (by positivity) (by positivity),?_⟩
  calc
    _ = (a+(u+v)^2)*(a+(u-v)^2) := rfl
    _ ≤ (a+u^2+v^2)^2 := by nlinarith only [sq_nonneg (2*u*v)]
    _ = _ := by rw [hu,hv]

private theorem orbit_bound (a b c x y z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hweights : a+b+c = 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : x+y+z = 1) :
    (realOrbit a b c x y z).eval 1 ≤ ((1+2*a)/3)^6 := by
  obtain ⟨hx₀,hx'⟩ := pair_bound a b c x z ha (mul_nonneg hb hx) (mul_nonneg hc hz)
  obtain ⟨hy₀,hy'⟩ := pair_bound a b c y x ha (mul_nonneg hb hy) (mul_nonneg hc hx)
  obtain ⟨hz₀,hz'⟩ := pair_bound a b c z y ha (mul_nonneg hb hz) (mul_nonneg hc hy)
  have hh : ((a+b*x+c*z)+(a+b*y+c*x)+(a+b*z+c*y))/3 = (1+2*a)/3 := by
    linear_combination (b+c)/3*hs + hweights/3
  have ham := amgm_three (a+b*x+c*z) (a+b*y+c*x) (a+b*z+c*y)
    (by positivity) (by positivity) (by positivity)
  rw [hh] at ham
  calc
    _ ≤ (a+b*x+c*z)^2*(a+b*y+c*x)^2*(a+b*z+c*y)^2 := by
      simp only [realOrbit,Polynomial.eval_mul]
      exact mul_le_mul (mul_le_mul hx' hy' hy₀ (by positivity)) hz' hz₀ (by positivity)
    _ ≤ _ := by
      have h := pow_le_pow_left₀
        (by positivity : 0 ≤ (a+b*x+c*z)*(a+b*y+c*x)*(a+b*z+c*y)) ham 2
      simpa only [mul_pow,← pow_mul] using h

def angleFactor : ℝ := (1/2)^20*(11/36)^12

private theorem realIcosahedral_bound (r : ℕ) (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x+y+z = 1) : (realIcosahedral r x y z).eval 1 ≤ angleFactor^r := by
  let a := highWeightReal
  let b := lowWeightReal
  let h : ℝ := 1/4
  have hh : 0 ≤ h := by norm_num [h]
  have hs₁ : h+a+b = 1 := weight_sum
  have hs₂ : a+b+h = 1 := by linarith
  have hs₃ : b+h+a = 1 := by linarith
  have hc := cubic_bound x y z hx hy hz hs
  have hA := orbit_bound h a b x y z hh highWeight_nonneg lowWeight_nonneg hs₁ hx hy hz hs
  have hB := orbit_bound a b h x y z highWeight_nonneg lowWeight_nonneg hh hs₂ hx hy hz hs
  have hC := orbit_bound b h a x y z lowWeight_nonneg hh highWeight_nonneg hs₃ hx hy hz hs
  have hprod : (realCubic x y z).eval 1^2 *
      (realOrbit h a b x y z).eval 1^2 *
      (realOrbit a b h x y z).eval 1^2 *
      (realOrbit b h a x y z).eval 1^2 ≤ angleFactor := by
    calc
      _ ≤ ((1/2:ℝ)^4)^2 * (((1+2*h)/3)^6)^2 * (((1+2*a)/3)^6)^2 * (((1+2*b)/3)^6)^2 := by
        gcongr
        · exact (good_cubic x y z).1
        · exact (good_orbit _ _ _ _ _ _ hh).1
        · exact (good_orbit _ _ _ _ _ _ highWeight_nonneg).1
        · exact (good_orbit _ _ _ _ _ _ lowWeight_nonneg).1
      _ = _ := by
        unfold angleFactor h a b
        norm_num only [show (1+2*(1/4:ℝ))/3 = 1/2 by norm_num, ← pow_mul, Nat.reduceMul]
        rw [mul_assoc,← mul_pow,golden_means]
        norm_num
  simp only [realIcosahedral,Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_X,one_mul]
  exact pow_le_pow_left₀ (by positivity) hprod r

def axisScale : ℝ := (3:ℝ)^45 * angleFactor

def scaledMomentPoly (r : ℕ) : SquarePoly :=
  C ((3:ℂ)^(45*r)) * squareDirection (traceAmplitude (60*r) (squaredAlphabet r))

private theorem eval_map_one (p : Polynomial ℝ) :
    (p.map Complex.ofRealHom).eval 1 = ((p.eval 1 : ℝ) : ℂ) := by
  simpa only [map_one,Complex.ofRealHom_eq_coe,Complex.ofReal_one] using
    Polynomial.eval_map_apply (p := p) Complex.ofRealHom (1:ℝ)

theorem scaledMomentPoly_bound (r : ℕ) (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x+y+z = 1) : ‖eval ![(x:ℂ),(y:ℂ),(z:ℂ)] (scaledMomentPoly r)‖ ≤
      (120*(r:ℝ)+1)*(axisScale*halfSquare x y z)^r := by
  let H := halfSquare x y z
  let p := realIcosahedral r x y z
  let A := (120*(r:ℝ)+1)*p.eval 1-2*p.derivative.eval 1
  obtain ⟨hP,hD,hDB⟩ := good_icosahedral r x y z
  have hP' := realIcosahedral_bound r x y z hx hy hz hs
  have hH : 0 ≤ H := halfSquare_nonneg x y z hx hy hz
  have hA : 0 ≤ A := by
    unfold A p
    push_cast at hDB
    nlinarith only [hDB,hP,mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hP]
  have hA' : A ≤ (120*(r:ℝ)+1)*p.eval 1 := by unfold A p; linarith
  have hvalue : (specialize x y z (squaredAlphabet r)).eval 1 =
      (((-H)^r * p.eval 1 : ℝ) : ℂ) := by
    rw [specialize_icosahedral r x y z hx hy hz]
    simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,eval_map_one]
    push_cast
    rfl
  have hder : (specialize x y z (pderiv 0 (squaredAlphabet r))).eval 1 =
      (((-H)^r * p.derivative.eval 1 : ℝ) : ℂ) := by
    rw [specialize_pderiv,specialize_icosahedral r x y z hx hy hz,← Polynomial.C_pow,
      Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add,Polynomial.derivative_map]
    simp only [Polynomial.eval_mul,Polynomial.eval_C,eval_map_one]
    push_cast
    rfl
  have hEval : eval ![(x:ℂ),(y:ℂ),(z:ℂ)] (scaledMomentPoly r) =
      (((3:ℝ)^(45*r)*(-H)^r*A : ℝ) : ℂ) := by
    rw [scaledMomentPoly,eval_mul,eval_C,eval_squareDirection,traceAmplitude_apply]
    simp only [map_mul,map_sub,Polynomial.eval_sub,Polynomial.eval_mul,specialize_zero,Polynomial.eval_X,
      hvalue,hder]
    simp [specialize,A]
    ring
  rw [hEval,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < (3:ℝ)^(45*r)),
    abs_pow,abs_neg,abs_of_nonneg hH,abs_of_nonneg hA]
  calc
    _ ≤ (3:ℝ)^(45*r)*H^r*((120*(r:ℝ)+1)*p.eval 1) := mul_le_mul_of_nonneg_left hA' (by positivity)
    _ ≤ (3:ℝ)^(45*r)*H^r*((120*(r:ℝ)+1)*angleFactor^r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP' (by positivity)) (by positivity)
    _ = _ := by rw [axisScale,pow_mul (3:ℝ),mul_pow,mul_pow]; ring

end TP144.Qu.Icosahedral

#print axioms TP144.Qu.Icosahedral.scaledMomentPoly_bound
