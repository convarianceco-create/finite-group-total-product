module

public import Proof.WGOctahedralPair

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Squaring the octahedral alphabet product gives a polynomial in squared coordinates. -/
noncomputable section
namespace TP144.Qu.Octahedral
open MvPolynomial Finset

def halfForm : Forms :=
  X 1*X 2*X 3*((X 1-X 2)*(X 1-X 3)*(X 2-X 3))^2

def cubeForm : Forms :=
  ((X 0+X 1-X 2-X 3)^2-4*X 0*X 1-4*X 2*X 3)^2-64*(X 0*X 1*X 2*X 3)

def quarterForm : Forms := (X 0-X 1)*(X 0-X 2)*(X 0-X 3)

def squaredOctahedral (r : ℕ) : Forms :=
  (X 0*halfForm)^r * cubeForm^(2*r) * quarterForm^(2*r)

private def axesRaw : Forms :=
  X 0*X 1*X 2*X 3 * ((X 1+X 2)*(X 1-X 2)) * ((X 1+X 3)*(X 1-X 3)) *
    ((X 2+X 3)*(X 2-X 3))

private theorem raw_factorization :
    rawOctahedral = axesRaw * expand 2 cubeForm * expand 2 quarterForm := by
  unfold rawOctahedral
  rw [Fin.prod_univ_add (fun j : Fin (10+(8+6)) => formQ (lift j)),
    Fin.prod_univ_add (fun j : Fin (8+6) => formQ (lift (Fin.natAdd 10 j)))]
  have h₀ : (∏ j : Fin 10, formQ (lift (Fin.castAdd (8+6) j))) = axesRaw := by
    simp [Fin.prod_univ_succ, lift, formQ, axesRaw]
    ring
  have h₁ : (∏ j : Fin 8, formQ (lift (Fin.natAdd 10 (Fin.castAdd 6 j)))) = expand 2 cubeForm := by
    simp [Fin.prod_univ_succ,lift,formQ,cubeForm,expand_X,map_ofNat]
    ring
  have h₂ : (∏ j : Fin 6, formQ (lift (Fin.natAdd 10 (Fin.natAdd 8 j)))) = expand 2 quarterForm := by
    simp [Fin.prod_univ_succ,lift,formQ,quarterForm,expand_X]
    ring
  rw [h₀,h₁,h₂,mul_assoc]

theorem rawOctahedral_even (r : ℕ) :
    rawOctahedral^(2*r) = expand 2 (squaredOctahedral r) := by
  have h : axesRaw^2 = expand 2 (X 0*halfForm) := by
    simp [axesRaw,halfForm,expand_X]
    ring
  rw [raw_factorization,mul_pow,mul_pow,pow_mul axesRaw,h]
  simp only [squaredOctahedral,map_mul,map_pow]

theorem squaredOctahedral_homogeneous (r : ℕ) : (squaredOctahedral r).IsHomogeneous (24*r) := by
  have h (i : Fin 4) : (X i : Forms).IsHomogeneous 1 := isHomogeneous_X ℂ i
  have hhalf : halfForm.IsHomogeneous 9 := by
    unfold halfForm
    exact ((h 1).mul (h 2) |>.mul (h 3)).mul
      (((h 1).sub (h 2) |>.mul ((h 1).sub (h 3)) |>.mul ((h 2).sub (h 3))).pow 2)
  have hquarter : quarterForm.IsHomogeneous 3 := by
    unfold quarterForm
    exact ((h 0).sub (h 1) |>.mul ((h 0).sub (h 2))).mul ((h 0).sub (h 3))
  have hf (c : ℂ) (i j : Fin 4) : (C c * X i * X j : Forms).IsHomogeneous 2 :=
    by simpa only [← mul_assoc] using ((h i).mul (h j)).C_mul c
  have hc : cubeForm.IsHomogeneous 4 := by
    unfold cubeForm
    have hL := ((((h 0).add (h 1)).sub (h 2)).sub (h 3)).pow 2
    have hR := ((((h 0).mul (h 1)).mul (h 2)).mul (h 3)).C_mul (64:ℂ)
    simpa only [map_ofNat] using (((hL.sub (hf 4 0 1)).sub (hf 4 2 3)).pow 2).sub hR
  unfold squaredOctahedral
  have ht := (((h 0).mul hhalf).pow r |>.mul (hc.pow (2*r))).mul (hquarter.pow (2*r))
  convert ht using 1
  ring

end TP144.Qu.Octahedral

#print axioms TP144.Qu.Octahedral.rawOctahedral_even
#print axioms TP144.Qu.Octahedral.squaredOctahedral_homogeneous

