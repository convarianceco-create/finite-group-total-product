module

public import Proof.WGOctahedralBlocks
public import Proof.WGOctahedralHalfTurn

@[expose] public section

/-! The octahedral product at fixed direction squares as a polynomial in the
scalar coordinate. -/
noncomputable section
namespace TP144.Qu.Octahedral
open MvPolynomial

def specialize (x y z : ℝ) : Forms →ₐ[ℂ] Polynomial ℂ :=
  aeval ![Polynomial.X,Polynomial.C (-(x : ℂ)),Polynomial.C (-(y : ℂ)),Polynomial.C (-(z : ℂ))]

@[simp] theorem specialize_zero (x y z : ℝ) :
    specialize x y z (X 0) = Polynomial.X := by simp [specialize]
@[simp] theorem specialize_one (x y z : ℝ) :
    specialize x y z (X 1) = Polynomial.C (-(x : ℂ)) := by simp [specialize]
@[simp] theorem specialize_two (x y z : ℝ) :
    specialize x y z (X 2) = Polynomial.C (-(y : ℂ)) := by simp [specialize]
@[simp] theorem specialize_three (x y z : ℝ) :
    specialize x y z (X 3) = Polynomial.C (-(z : ℂ)) := by simp [specialize]

theorem specialize_pderiv (x y z : ℝ) (p : Forms) :
    specialize x y z (pderiv 0 p) = (specialize x y z p).derivative := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [specialize]
  | add p q hp hq => simp [hp,hq,Polynomial.derivative_add]
  | mul_X p i hp =>
    rw [pderiv_mul,map_add,map_mul,map_mul,map_mul,Polynomial.derivative_mul,hp]
    fin_cases i <;> simp [pderiv_X]

theorem eval_squareDirection (x y z : ℝ) (p : Forms) :
    eval ![(x:ℂ),(y:ℂ),(z:ℂ)] (squareDirection p) = (specialize x y z p).eval 1 := by
  have he : (aeval ![(x:ℂ),(y:ℂ),(z:ℂ)]).comp squareDirection =
      (Polynomial.aeval (1:ℂ)).comp (specialize x y z) := by
    ext i
    simp only [AlgHom.comp_apply]
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      rw [squareDirection_X_succ, map_neg, aeval_X]
      fin_cases i <;> simp
  exact DFunLike.congr_fun he p

def cubicAngle {R : Type*} [CommRing R] (w a b c : R) : R :=
  (w+(a+b+c)^2)*(w+(a+b-c)^2)*(w+(a-b+c)^2)*(w+(a-b-c)^2)

def quarticAngle {R : Type*} [CommRing R] (w x y z : R) : R := (w+x)*(w+y)*(w+z)

private theorem cube_algebra {R : Type*} [CommRing R] (w a b c : R) :
    ((w + -(a^2) - -(b^2) - -(c^2))^2 - 4*w*(-(a^2)) - 4*(-(b^2))*(-(c^2)))^2 -
      64*(w*(-(a^2))*(-(b^2))*(-(c^2))) = cubicAngle w a b c := by
  unfold cubicAngle
  ring

private theorem specialize_cube (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    specialize x y z cubeForm =
      cubicAngle (Polynomial.X : Polynomial ℂ) (Polynomial.C (Real.sqrt x : ℂ))
        (Polynomial.C (Real.sqrt y : ℂ)) (Polynomial.C (Real.sqrt z : ℂ)) := by
  have hs (s : ℝ) (hs : 0 ≤ s) :
      (Polynomial.C (-(s:ℂ)) : Polynomial ℂ) = -((Polynomial.C (Real.sqrt s : ℂ))^2) := by
    rw [← map_pow,← map_neg]
    congr 1
    exact_mod_cast (congrArg Neg.neg (Real.sq_sqrt hs)).symm
  simp only [cubeForm,map_pow,map_sub,map_add,map_mul,specialize_zero,specialize_one,
    specialize_two,specialize_three,map_ofNat,hs x hx,hs y hy,hs z hz]
  exact cube_algebra _ _ _ _

def realOctahedral (r : ℕ) (x y z : ℝ) : Polynomial ℝ :=
  Polynomial.X^r *
    (cubicAngle Polynomial.X (Polynomial.C (Real.sqrt x)) (Polynomial.C (Real.sqrt y))
      (Polynomial.C (Real.sqrt z)))^(2*r) *
    (quarticAngle Polynomial.X (Polynomial.C x) (Polynomial.C y) (Polynomial.C z))^(2*r)

theorem specialize_octahedral (r : ℕ) (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    specialize x y z (squaredOctahedral r) =
      Polynomial.C ((-64*halfTurnSquare x y z : ℝ) : ℂ)^r *
        (realOctahedral r x y z).map (algebraMap ℝ ℂ) := by
  have hhalf : specialize x y z halfForm = Polynomial.C ((-64*halfTurnSquare x y z : ℝ) : ℂ) := by
    have hr : -64*halfTurnSquare x y z = -(x*y*z*((x-y)*(x-z)*(y-z))^2) := by
      unfold halfTurnSquare
      ring
    rw [hr]
    unfold halfForm
    simp only [map_mul,map_pow,map_sub,specialize_one,specialize_two,specialize_three]
    push_cast
    simp only [Polynomial.C_mul,Polynomial.C_pow,Polynomial.C_sub,Polynomial.C_neg]
    ring
  unfold squaredOctahedral realOctahedral
  have hReal (u : ℝ) : Complex.ofRealHom u = (u : ℂ) := rfl
  simp only [map_mul,map_pow,specialize_zero,hhalf,specialize_cube x y z hx hy hz,
    cubicAngle,quarticAngle,Polynomial.map_X,Polynomial.map_C,Polynomial.map_add,
    Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
    quarterForm,map_sub,specialize_one,specialize_two,specialize_three,
    show (algebraMap ℝ ℂ) = Complex.ofRealHom from rfl,hReal,Polynomial.C_neg,sub_neg_eq_add]
  ring

end TP144.Qu.Octahedral

#print axioms TP144.Qu.Octahedral.specialize_octahedral

