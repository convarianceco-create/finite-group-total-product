module

public import Proof.WGOctahedralSpecialize
public import Proof.WGOctahedralMomentBound
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The octahedral trace correction preserves the pointwise axis-product bound. -/
noncomputable section
namespace TP144.Qu.Octahedral
open MvPolynomial

def octaScale : ℝ := (3:ℝ)^18 / (2:ℝ)^28

def scaledMomentPoly (r : ℕ) : SquarePoly :=
  C ((octaScale^r : ℝ) : ℂ) * squareDirection (traceAmplitude (24*r) (squaredOctahedral r))

private def Good (p : Polynomial ℝ) (d : ℕ) : Prop :=
  0 ≤ p.eval 1 ∧ 0 ≤ p.derivative.eval 1 ∧ p.derivative.eval 1 ≤ (d : ℝ)*p.eval 1

private theorem good_linear (t : ℝ) (ht : 0 ≤ t) : Good (Polynomial.X+Polynomial.C t) 1 := by
  unfold Good
  simp only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,Polynomial.derivative_add,
    Polynomial.derivative_X,Polynomial.derivative_C,add_zero,Polynomial.eval_one,Nat.cast_one,one_mul]
  exact ⟨by linarith,by norm_num,by linarith⟩

private theorem good_mul {p q : Polynomial ℝ} {d e : ℕ} (hp : Good p d) (hq : Good q e) :
    Good (p*q) (d+e) := by
  obtain ⟨ha,hb,hc⟩ := hp
  obtain ⟨hd,he,hf⟩ := hq
  unfold Good
  simp only [Polynomial.eval_mul,Polynomial.derivative_mul,Polynomial.eval_add,Nat.cast_add]
  exact ⟨mul_nonneg ha hd,add_nonneg (mul_nonneg hb hd) (mul_nonneg ha he),by
    nlinarith only [mul_le_mul_of_nonneg_right hc hd,mul_le_mul_of_nonneg_left hf ha]⟩

private theorem good_pow {p : Polynomial ℝ} {d : ℕ} (hp : Good p d) (r : ℕ) :
    Good (p^r) (d*r) := by
  induction r with
  | zero => simp [Good]
  | succ r ih => simpa only [pow_succ,Nat.mul_succ] using good_mul ih hp

private theorem good_octa (r : ℕ) (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Good (realOctahedral r x y z) (15*r) := by
  have hX : Good Polynomial.X 1 := by simpa using good_linear 0 (by norm_num)
  have hQ : Good (cubicAngle Polynomial.X (Polynomial.C (Real.sqrt x))
      (Polynomial.C (Real.sqrt y)) (Polynomial.C (Real.sqrt z)) : Polynomial ℝ) 4 := by
    unfold cubicAngle
    simpa only [← Polynomial.C_add,← Polynomial.C_sub,← Polynomial.C_pow] using
      good_mul (good_mul (good_mul (good_linear _ (sq_nonneg (Real.sqrt x+Real.sqrt y+Real.sqrt z)))
        (good_linear _ (sq_nonneg (Real.sqrt x+Real.sqrt y-Real.sqrt z))))
        (good_linear _ (sq_nonneg (Real.sqrt x-Real.sqrt y+Real.sqrt z))))
        (good_linear _ (sq_nonneg (Real.sqrt x-Real.sqrt y-Real.sqrt z)))
  have hV : Good (quarticAngle Polynomial.X (Polynomial.C x) (Polynomial.C y) (Polynomial.C z) : Polynomial ℝ) 3 :=
    good_mul (good_mul (good_linear x hx) (good_linear y hy)) (good_linear z hz)
  unfold realOctahedral
  convert good_mul (good_mul (good_pow hX r) (good_pow hQ (2*r))) (good_pow hV (2*r)) using 1
  ring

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

private theorem eval_realOctahedral_bound (r : ℕ) (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x+y+z = 1) : (realOctahedral r x y z).eval 1 ≤ (16^2 * (64/27)^2)^r := by
  let a := Real.sqrt x
  let b := Real.sqrt y
  let c := Real.sqrt z
  have hsq : a^2+b^2+c^2 = 1 := by
    unfold a b c
    rwa [Real.sq_sqrt hx,Real.sq_sqrt hy,Real.sq_sqrt hz]
  have hQ : cubicAngle 1 a b c ≤ 16 := by
    unfold cubicAngle
    have h := amgm_four (1+(a+b+c)^2) (1+(a+b-c)^2) (1+(a-b+c)^2) (1+(a-b-c)^2)
      (by positivity) (by positivity) (by positivity) (by positivity)
    have he : (1+(a+b+c)^2+ (1+(a+b-c)^2) + (1+(a-b+c)^2) + (1+(a-b-c)^2))/4 = 2 := by
      nlinarith only [hsq]
    rw [he] at h
    norm_num at h ⊢
    exact h
  have hV : quarticAngle 1 x y z ≤ 64/27 := by
    unfold quarticAngle
    have h := amgm_three (1+x) (1+y) (1+z) (by positivity) (by positivity) (by positivity)
    have he : (1+x+(1+y)+(1+z))/3 = 4/3 := by linarith
    rw [he] at h
    norm_num at h ⊢
    exact h
  have hQ₀ : 0 ≤ cubicAngle 1 a b c := by unfold cubicAngle; positivity
  have hV₀ : 0 ≤ quarticAngle 1 x y z := by unfold quarticAngle; positivity
  have h := mul_le_mul (pow_le_pow_left₀ hQ₀ hQ (2*r)) (pow_le_pow_left₀ hV₀ hV (2*r))
    (pow_nonneg hV₀ _) (by positivity)
  simpa only [realOctahedral,cubicAngle,quarticAngle,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,one_pow,one_mul,
    ← mul_pow,← pow_mul,a,b,c] using h

private theorem eval_map_one (p : Polynomial ℝ) :
    (p.map (algebraMap ℝ ℂ)).eval 1 = ((p.eval (1:ℝ) : ℝ) : ℂ) := by
  have he (x : ℝ) : algebraMap ℝ ℂ x = (x : ℂ) := rfl
  simpa only [map_one,he,Complex.ofReal_one] using Polynomial.eval_map_apply (p := p) (algebraMap ℝ ℂ) (1:ℝ)

theorem scaledMomentPoly_bound (r : ℕ) (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x+y+z = 1) :
    ‖eval ![(x:ℂ),(y:ℂ),(z:ℂ)] (scaledMomentPoly r)‖ ≤
      (48*(r:ℝ)+1)*((729/2)^2*halfTurnSquare x y z)^r := by
  let H := halfTurnSquare x y z
  let p := realOctahedral r x y z
  let A := (48*(r:ℝ)+1)*p.eval 1-2*p.derivative.eval 1
  obtain ⟨hP,hD,hDB⟩ := good_octa r x y z hx hy hz
  have hP' : p.eval 1 ≤ (16^2*(64/27)^2)^r := eval_realOctahedral_bound r x y z hx hy hz hs
  have hA : 0 ≤ A := by
    unfold A p
    push_cast at hDB
    nlinarith only [hDB,hP,mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hP]
  have hA' : A ≤ (48*(r:ℝ)+1)*p.eval 1 := by unfold A p; linarith
  have hH : 0 ≤ H := halfTurnSquare_nonneg hx hy hz
  have hS : 0 ≤ octaScale := by unfold octaScale; positivity
  have hvalue : (specialize x y z (squaredOctahedral r)).eval 1 =
      (((-64*H)^r * p.eval 1 : ℝ) : ℂ) := by
    rw [specialize_octahedral r x y z hx hy hz]
    simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,eval_map_one]
    push_cast
    rfl
  have hder : (specialize x y z (pderiv 0 (squaredOctahedral r))).eval 1 =
      (((-64*H)^r * p.derivative.eval 1 : ℝ) : ℂ) := by
    rw [specialize_pderiv,specialize_octahedral r x y z hx hy hz]
    rw [← Polynomial.C_pow, Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add,
      Polynomial.derivative_map]
    simp only [Polynomial.eval_mul,Polynomial.eval_C,eval_map_one]
    push_cast
    rfl
  have hEval : eval ![(x:ℂ),(y:ℂ),(z:ℂ)] (scaledMomentPoly r) =
      (((octaScale^r * (-64*H)^r) * A : ℝ) : ℂ) := by
    rw [scaledMomentPoly,eval_mul,eval_C,eval_squareDirection,traceAmplitude_apply]
    simp only [map_mul,map_sub,Polynomial.eval_sub,Polynomial.eval_mul,specialize_zero,Polynomial.eval_X,
      hvalue,hder]
    simp [specialize,A]
    ring
  rw [hEval,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hS _),abs_pow,
    show -64*H = -(64*H) by ring,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 64*H),abs_of_nonneg hA]
  calc
    _ ≤ (octaScale^r * (64*H)^r) * ((48*(r:ℝ)+1)*p.eval 1) :=
      mul_le_mul_of_nonneg_left hA' (by positivity)
    _ ≤ (octaScale^r * (64*H)^r) * ((48*(r:ℝ)+1)*(16^2*(64/27)^2)^r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP' (by positivity)) (by positivity)
    _ = (48*(r:ℝ)+1) * ((octaScale*64*(16^2*(64/27)^2))*H)^r := by
      simp only [mul_pow]
      ring
    _ = _ := by
      have he : (octaScale*64)*(16^2*(64/27)^2) = (729/2)^2 := by unfold octaScale; norm_num
      rw [he]

theorem scaledMomentPoly_norm_bound (r : ℕ) (hr : 0 < r) :
    ‖moment true (scaledMomentPoly r)‖ ≤ 672/1000 :=
  norm_moment_le_of_axis_bound r hr (scaledMomentPoly r) (scaledMomentPoly_bound r)

end TP144.Qu.Octahedral

#print axioms TP144.Qu.Octahedral.scaledMomentPoly_norm_bound

