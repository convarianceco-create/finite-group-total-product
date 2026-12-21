module

public import Proof.WGIcosahedralHalfTurn
public import Proof.WGOctahedralSpecialize

@[expose] public section

/-! Specialization of the icosahedral trace polynomial at a fixed direction. -/

noncomputable section
namespace TP144.Qu.Icosahedral

open MvPolynomial Octahedral HalfTurn

private theorem highWeight_cast : (highWeightReal : ℂ) = highWeight := by
  have hs : ((Real.sqrt 5 : ℂ))^2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  unfold highWeightReal highWeight highTrace
  push_cast
  linear_combination -hs/16

private theorem lowWeight_cast : (lowWeightReal : ℂ) = lowWeight := by
  have hs : ((Real.sqrt 5 : ℂ))^2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  unfold lowWeightReal lowWeight lowTrace
  push_cast
  linear_combination -hs/16

theorem highWeight_nonneg : 0 ≤ highWeightReal := by unfold highWeightReal; positivity

theorem lowWeight_nonneg : 0 ≤ lowWeightReal := by
  have h : Real.sqrt 5 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  unfold lowWeightReal
  linarith

theorem weight_sum : (1/4 : ℝ) + highWeightReal + lowWeightReal = 1 := by
  unfold highWeightReal lowWeightReal
  ring

theorem golden_means : ((1+2*highWeightReal)/3)*((1+2*lowWeightReal)/3) = 11/36 := by
  unfold highWeightReal lowWeightReal
  linear_combination (-1/144 : ℝ)*Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

private theorem map_discriminant {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a b c : R) :
    f (discriminant a b c) = discriminant (f a) (f b) (f c) := by
  simp [discriminant,map_ofNat]

private theorem map_halfOrbit {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a b c x y z : R) :
    f (halfOrbit a b c x y z) = halfOrbit (f a) (f b) (f c) (f x) (f y) (f z) := by
  simp only [halfOrbit,map_mul,map_discriminant]

private theorem specializeC (x y z : ℝ) (a : ℂ) :
    specialize x y z (C a) = Polynomial.C a := by
  rw [specialize,aeval_C,Polynomial.C_eq_algebraMap]

private theorem specializeD (x y z : ℝ) (a b c : Forms) :
    specialize x y z (discriminant a b c) =
      discriminant (specialize x y z a) (specialize x y z b) (specialize x y z c) :=
  map_discriminant (specialize x y z).toRingHom a b c

private theorem specializeH (x y z : ℝ) (a b c d e f : Forms) :
    specialize x y z (halfOrbit a b c d e f) =
      halfOrbit (specialize x y z a) (specialize x y z b) (specialize x y z c)
        (specialize x y z d) (specialize x y z e) (specialize x y z f) :=
  map_halfOrbit (specialize x y z).toRingHom a b c d e f

private theorem discr_neg {R : Type*} [CommRing R] (a b c : R) :
    discriminant (-a) (-b) (-c) = discriminant a b c := by
  unfold discriminant
  ring

private theorem discr_pair {R : Type*} [CommRing R] (w a b : R) :
    discriminant w (-(a^2)) (-(b^2)) = (w+(a+b)^2)*(w+(a-b)^2) := by
  unfold discriminant
  ring

def realCubic (x y z : ℝ) : Polynomial ℝ :=
  Polynomial.C ((1/2)^8) * cubicAngle Polynomial.X (Polynomial.C (Real.sqrt x))
    (Polynomial.C (Real.sqrt y)) (Polynomial.C (Real.sqrt z))

def realPair (a b c x y : ℝ) : Polynomial ℝ :=
  (Polynomial.C a * Polynomial.X + Polynomial.C ((Real.sqrt (b*x)+Real.sqrt (c*y))^2)) *
  (Polynomial.C a * Polynomial.X + Polynomial.C ((Real.sqrt (b*x)-Real.sqrt (c*y))^2))

def realOrbit (a b c x y z : ℝ) : Polynomial ℝ :=
  realPair a b c x z * realPair a b c y x * realPair a b c z y

def realIcosahedral (r : ℕ) (x y z : ℝ) : Polynomial ℝ :=
  (Polynomial.X *
    (realCubic x y z)^2 *
    (realOrbit (1/4) highWeightReal lowWeightReal x y z)^2 *
    (realOrbit highWeightReal lowWeightReal (1/4) x y z)^2 *
    (realOrbit lowWeightReal (1/4) highWeightReal x y z)^2)^r

private theorem negative_square_cast (s : ℝ) (hs : 0 ≤ s) :
    (Polynomial.C (-(s:ℂ)) : Polynomial ℂ) = -(Polynomial.C (Real.sqrt s : ℂ))^2 := by
  rw [← map_pow,← map_neg]
  congr 1
  exact_mod_cast (congrArg Neg.neg (Real.sq_sqrt hs)).symm

private theorem specialize_cubeBlock (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    specialize x y z cubeBlock = (realCubic x y z).map Complex.ofRealHom := by
  have h (w a b c : Polynomial ℂ) :
      ((w + -(a^2) - -(b^2) - -(c^2))^2 - 4*w*(-(a^2)) - 4*(-(b^2))*(-(c^2)))^2 -
        64*(w*(-(a^2))*(-(b^2))*(-(c^2))) = cubicAngle w a b c := by
    unfold cubicAngle
    ring
  simp only [cubeBlock,cubeForm,map_mul,map_sub,map_add,map_pow,map_ofNat,specialize_zero,
    specialize_one,specialize_two,specialize_three,negative_square_cast x hx,
    negative_square_cast y hy,negative_square_cast z hz,specializeC,h,realCubic,
    cubicAngle,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_pow,
    Polynomial.map_C,Polynomial.map_X,Complex.ofRealHom_eq_coe,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat]

private theorem map_realPair (a b c x y : ℝ) (hx : 0 ≤ b*x) (hy : 0 ≤ c*y) :
    (realPair a b c x y).map Complex.ofRealHom =
      discriminant (Polynomial.C (a:ℂ)*Polynomial.X) (Polynomial.C (-(b*x:ℝ):ℂ))
        (Polynomial.C (-(c*y:ℝ):ℂ)) := by
  rw [negative_square_cast _ hx,negative_square_cast _ hy,discr_pair]
  simp only [realPair,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_pow,
    Polynomial.map_C,Polynomial.map_X,Complex.ofRealHom_eq_coe,
    Polynomial.C_pow,Polynomial.C_add,Polynomial.C_sub]

private theorem specialize_pairedOrbit (a b c x y z : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    specialize x y z (pairedOrbit (C (a:ℂ)) (C (b:ℂ)) (C (c:ℂ)) (X 0) (X 1) (X 2) (X 3)) =
      (realOrbit a b c x y z).map Complex.ofRealHom := by
  simp only [pairedOrbit,realOrbit,Polynomial.map_mul,map_realPair a b c x z (mul_nonneg hb hx) (mul_nonneg hc hz),
    map_realPair a b c y x (mul_nonneg hb hy) (mul_nonneg hc hx),
    map_realPair a b c z y (mul_nonneg hb hz) (mul_nonneg hc hy)]
  simp only [map_mul,specializeD,specialize_zero,specialize_one,specialize_two,specialize_three,specializeC]
  simp only [← Polynomial.C_mul,Complex.ofReal_mul,mul_neg]

private theorem specialize_half_product (x y z : ℝ) :
    specialize x y z ((X 1*X 2*X 3)*goldenHalfForm^2) =
      Polynomial.C ((-halfSquare x y z : ℝ) : ℂ) := by
  have hs : smallWeight = ((1/4 : ℝ) : ℂ) := by norm_num [smallWeight]
  let F : ℝ →+* Polynomial ℂ := Polynomial.C.comp Complex.ofRealHom
  have hF (q : ℝ) : F q = Polynomial.C (q:ℂ) := rfl
  have hH : specialize x y z goldenHalfForm =
      F (halfOrbit (1/4) highWeightReal lowWeightReal x y z) := by
    rw [goldenHalfForm,specializeH,hs,← highWeight_cast,← lowWeight_cast,map_halfOrbit]
    simp only [specializeC,specialize_one,specialize_two,specialize_three,hF,halfOrbit,Polynomial.C_neg,
      mul_neg,discr_neg]
  have hn (t : ℝ) : Polynomial.C (-(t:ℂ)) = F (-t) := by
    rw [hF,Complex.ofReal_neg]
  simp only [map_mul,map_pow,specialize_one,specialize_two,specialize_three,hH,hn x,hn y,hn z]
  change F (-x)*F (-y)*F (-z)*(F (halfOrbit (1/4) highWeightReal lowWeightReal x y z))^2 =
    F (-halfSquare x y z)
  rw [← map_mul,← map_mul,← map_pow,← map_mul]
  apply congrArg F
  unfold halfSquare
  ring

private theorem half_first {R : Type*} [CommMonoid R] (a b c d e f g : R) :
    a*b*c*d*e*f*g = (b*c*d*f)*(a*e*g) := by
  ac_rfl

set_option maxHeartbeats 900000 in
theorem specialize_icosahedral (r : ℕ) (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    specialize x y z (squaredAlphabet r) =
      Polynomial.C ((-halfSquare x y z : ℝ) : ℂ)^r *
        (realIcosahedral r x y z).map Complex.ofRealHom := by
  have hs : smallWeight = ((1/4 : ℝ) : ℂ) := by norm_num [smallWeight]
  have h₀ : 0 ≤ (1/4 : ℝ) := by norm_num
  have h₁ := specialize_pairedOrbit (1/4) highWeightReal lowWeightReal x y z
    highWeight_nonneg lowWeight_nonneg hx hy hz
  have h₂ := specialize_pairedOrbit highWeightReal lowWeightReal (1/4) x y z
    lowWeight_nonneg h₀ hx hy hz
  have h₃ := specialize_pairedOrbit lowWeightReal (1/4) highWeightReal x y z
    h₀ highWeight_nonneg hx hy hz
  have hsplit : squaredAlphabet r =
      (((X 1*X 2*X 3)*goldenHalfForm^2)*(X 0*cubeBlock^2*goldenPairForm^2))^r := by
    exact congrArg (· ^ r) (half_first (X 0) (X 1) (X 2) (X 3)
      (cubeBlock^2) (goldenHalfForm^2) (goldenPairForm^2))
  rw [hsplit,map_pow,map_mul,specialize_half_product,mul_pow]
  apply congrArg (fun f : Polynomial ℂ => Polynomial.C ((-halfSquare x y z : ℝ) : ℂ)^r * f)
  simp only [map_mul,map_pow,specialize_zero,specialize_cubeBlock x y z hx hy hz,goldenPairForm,
    hs,← highWeight_cast,← lowWeight_cast,h₁,h₂,h₃,realIcosahedral,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_X,mul_pow,mul_assoc]

end TP144.Qu.Icosahedral

#print axioms TP144.Qu.Icosahedral.specialize_icosahedral
