module

public import Proof.WGIcosahedralPair
public import Proof.WGOctahedralBlocks

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Each four-sign icosahedral block is quadratic in squared coordinates. -/
noncomputable section
namespace TP144.Qu.Icosahedral
open MvPolynomial Finset

def discriminant {R : Type*} [CommRing R] (a b c : R) : R :=
  (a+b+c)^2 - 4*(a*b+a*c+b*c)

def halfOrbit {R : Type*} [CommRing R] (a b c x y z : R) : R :=
  discriminant (a*x) (b*y) (c*z) *
  discriminant (a*y) (b*z) (c*x) *
  discriminant (a*z) (b*x) (c*y)

def pairedOrbit {R : Type*} [CommRing R] (a b c w x y z : R) : R :=
  discriminant (a*w) (b*x) (c*z) *
  discriminant (a*w) (b*y) (c*x) *
  discriminant (a*w) (b*z) (c*y)

def cubeBlock : Forms := C ((1/2:ℂ)^8) * Octahedral.cubeForm

def smallWeight : ℂ := (1/2)^2
def highWeight : ℂ := (highTrace/2)^2
def lowWeight : ℂ := (lowTrace/2)^2

private def goldenPiece (j : Fin 12) : Forms :=
  let a := C smallWeight
  let b := C highWeight
  let c := C lowWeight
  ![discriminant (a*X 1) (b*X 2) (c*X 3),
    discriminant (a*X 3) (b*X 1) (c*X 2),
    discriminant (a*X 2) (b*X 3) (c*X 1),
    discriminant (a*X 0) (b*X 3) (c*X 2),
    discriminant (a*X 0) (b*X 1) (c*X 3),
    discriminant (a*X 0) (b*X 2) (c*X 1),
    discriminant (b*X 0) (c*X 3) (a*X 2),
    discriminant (b*X 0) (c*X 2) (a*X 1),
    discriminant (b*X 0) (c*X 1) (a*X 3),
    discriminant (c*X 0) (a*X 3) (b*X 2),
    discriminant (c*X 0) (a*X 1) (b*X 3),
    discriminant (c*X 0) (a*X 2) (b*X 1)] j

def goldenHalfForm : Forms := halfOrbit (C smallWeight) (C highWeight) (C lowWeight) (X 1) (X 2) (X 3)

def goldenPairForm : Forms :=
  pairedOrbit (C smallWeight) (C highWeight) (C lowWeight) (X 0) (X 1) (X 2) (X 3) *
  pairedOrbit (C highWeight) (C lowWeight) (C smallWeight) (X 0) (X 1) (X 2) (X 3) *
  pairedOrbit (C lowWeight) (C smallWeight) (C highWeight) (X 0) (X 1) (X 2) (X 3)

private theorem gold_sign_form (j : Fin 12) :
    (∏ e : Bool, ∏ f : Bool, form (Sum.inr (j,e,f))) = expand 2 (goldenPiece j) := by
  have hc : C (((2 : ℂ)^2)⁻¹) = (C ((2 : ℂ)⁻¹) : Forms)^2 := by
    rw [← map_pow,inv_pow]
  fin_cases j <;>
    simp only [form,Fin.sum_univ_four,coordinates_golden,Function.comp_apply] <;>
    simp [evenPermutations,goldenPiece,smallWeight,highWeight,lowWeight,discriminant,expand_X,
      signed,map_pow,map_neg,map_ofNat] <;>
    rw [hc] <;> ring

private theorem arrange_golden {R : Type*} [CommMonoid R] (a : Fin 12 → R) :
    (∏ j, a j) = (a 0*a 2*a 1)*((a 4*a 5*a 3)*(a 8*a 7*a 6)*(a 10*a 11*a 9)) := by
  simp [Fin.prod_univ_succ]
  change a 0*(a 1*(a 2*(a 3*(a 4*(a 5*(a 6*(a 7*(a 8*(a 9*(a 10*a 11)))))))))) = _
  ac_rfl

private theorem gold_product :
    (∏ j : Fin 12, ∏ e : Bool, ∏ f : Bool, form (Sum.inr (j,e,f))) =
      expand 2 (goldenHalfForm*goldenPairForm) := by
  simp_rw [gold_sign_form]
  rw [← map_prod,arrange_golden]
  rfl

private theorem axes_form (a : Fin 4) : form (Sum.inl (Sum.inl a)) = X a := by
  rw [form,Finset.sum_eq_single a]
  · simp [coordinates_axis]
  · intro b _ h
    simp [coordinates_axis,h.symm]
  · simp

private theorem tetra_product :
    (∏ e : Bool, ∏ f : Bool, ∏ g : Bool, form (Sum.inl (Sum.inr (e,f,g)))) =
      expand 2 cubeBlock := by
  have hc : C ((1/2:ℂ)^8) = (C (1/2) : Forms)^8 := by rw [map_pow]
  simp only [form,Fin.sum_univ_four,coordinates_tetra,Fintype.prod_bool,cubeBlock,hc]
  simp [signed,Octahedral.cubeForm,expand_X,map_pow,map_neg,map_ofNat]
  ring

private theorem alphabet_factor :
    alphabetForm = (X 0*X 1*X 2*X 3) * expand 2 cubeBlock *
      expand 2 (goldenHalfForm*goldenPairForm) := by
  unfold alphabetForm
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp only [Fintype.prod_prod_type,axes_form,Fin.prod_univ_four,tetra_product,gold_product]

def squaredAlphabet (r : ℕ) : Forms :=
    ((X 0*X 1*X 2*X 3) * cubeBlock^2 * goldenHalfForm^2 * goldenPairForm^2)^r

theorem alphabet_even (r : ℕ) : alphabetForm^(2*r) = expand 2 (squaredAlphabet r) := by
  have h : (X 0*X 1*X 2*X 3 : Forms)^2 = expand 2 (X 0*X 1*X 2*X 3) := by
    simp [expand_X,mul_pow]
  calc
    _ = ((X 0*X 1*X 2*X 3)^2 * (expand 2 cubeBlock)^2 *
        (expand 2 (goldenHalfForm*goldenPairForm))^2)^r := by
      rw [alphabet_factor,pow_mul]
      simp only [mul_pow]
    _ = _ := by
      rw [h]
      simp only [squaredAlphabet,map_mul,map_pow,mul_pow,mul_assoc]

private theorem discriminant_homogeneous {a b c : Forms}
    (ha : a.IsHomogeneous 1) (hb : b.IsHomogeneous 1) (hc : c.IsHomogeneous 1) :
    (discriminant a b c).IsHomogeneous 2 := by
  have hR := (((ha.mul hb).add (ha.mul hc)).add (hb.mul hc)).C_mul (4 : ℂ)
  have h := (((ha.add hb).add hc).pow 2).sub hR
  simpa only [discriminant,map_ofNat] using h

private theorem half_homogeneous (a b c : ℂ) (x y z : Fin 4) :
    (halfOrbit (C a) (C b) (C c) (X x) (X y) (X z)).IsHomogeneous 6 := by
  have h (i : Fin 4) (k : ℂ) := (isHomogeneous_X ℂ i).C_mul k
  exact ((discriminant_homogeneous (h x a) (h y b) (h z c)).mul
    (discriminant_homogeneous (h y a) (h z b) (h x c))).mul
    (discriminant_homogeneous (h z a) (h x b) (h y c))

private theorem paired_homogeneous (a b c : ℂ) (w x y z : Fin 4) :
    (pairedOrbit (C a) (C b) (C c) (X w) (X x) (X y) (X z)).IsHomogeneous 6 := by
  have h (i : Fin 4) (k : ℂ) := (isHomogeneous_X ℂ i).C_mul k
  exact ((discriminant_homogeneous (h w a) (h x b) (h z c)).mul
    (discriminant_homogeneous (h w a) (h y b) (h x c))).mul
    (discriminant_homogeneous (h w a) (h z b) (h y c))

theorem squaredAlphabet_homogeneous (r : ℕ) : (squaredAlphabet r).IsHomogeneous (60*r) := by
  have h (i : Fin 4) := isHomogeneous_X ℂ i
  have haxes : (X 0*X 1*X 2*X 3 : Forms).IsHomogeneous 4 := (((h 0).mul (h 1)).mul (h 2)).mul (h 3)
  have hL := ((((h 0).add (h 1)).sub (h 2)).sub (h 3)).pow 2
  have hf (c : ℂ) (i j : Fin 4) : (C c * X i * X j : Forms).IsHomogeneous 2 := by
    simpa only [← mul_assoc] using ((h i).mul (h j)).C_mul c
  have hR := (((h 0).mul (h 1)).mul (h 2)).mul (h 3) |>.C_mul (64:ℂ)
  have hc : cubeBlock.IsHomogeneous 4 := by
    simpa only [cubeBlock,Octahedral.cubeForm,map_ofNat] using
      ((((hL.sub (hf 4 0 1)).sub (hf 4 2 3)).pow 2).sub hR).C_mul ((1/2:ℂ)^8)
  have hh : goldenHalfForm.IsHomogeneous 6 := half_homogeneous _ _ _ _ _ _
  have hp : goldenPairForm.IsHomogeneous 18 :=
    ((paired_homogeneous _ _ _ _ _ _ _).mul (paired_homogeneous _ _ _ _ _ _ _)).mul
      (paired_homogeneous _ _ _ _ _ _ _)
  exact (((haxes.mul (hc.pow 2)).mul (hh.pow 2)).mul (hp.pow 2)).pow r

end TP144.Qu.Icosahedral

#print axioms TP144.Qu.Icosahedral.alphabet_even
#print axioms TP144.Qu.Icosahedral.squaredAlphabet_homogeneous
