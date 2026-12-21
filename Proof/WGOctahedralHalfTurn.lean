module

public import Proof.WGSpinDirectionAverage

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The squared product of the nine octahedral half-turn normals. -/
noncomputable section
namespace TP144.Qu.Octahedral
open MvPolynomial Finset

def halfTurnSquare (x y z : ℝ) : ℝ :=
  x*y*z*((x-y)*(x-z)*(y-z))^2/64

def halfTurnPoly : SquarePoly :=
  C (1/64 : ℂ) * (X 0*X 1*X 2*((X 0-X 1)*(X 0-X 2)*(X 1-X 2))^2)

theorem halfTurnSquare_nonneg {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ halfTurnSquare x y z := by unfold halfTurnSquare; positivity

private theorem swap_first (x y z : ℝ) : halfTurnSquare x y z = halfTurnSquare y x z := by
  unfold halfTurnSquare
  ring

private theorem swap_last (x y z : ℝ) : halfTurnSquare x y z = halfTurnSquare x z y := by
  unfold halfTurnSquare
  ring

private theorem rotate (x y z : ℝ) : halfTurnSquare x y z = halfTurnSquare z x y := by
  rw [swap_last x y z, swap_first x z y]

set_option maxHeartbeats 1100000 in
private theorem bernstein_bound (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    halfTurnSquare (a/3) (a/3+b/2) (a/3+b/2+c) ≤ (a+b+c)^9 / 640000 := by
  apply sub_nonneg.mp
  unfold halfTurnSquare
  ring_nf
  positivity

private theorem ordered_bound (x y z : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hsum : x+y+z = 1) : halfTurnSquare x y z ≤ 1/640000 := by
  have h := bernstein_bound (3*x) (2*(y-x)) (z-y)
    (mul_nonneg (by norm_num) hx) (mul_nonneg (by norm_num) (sub_nonneg.mpr hxy)) (sub_nonneg.mpr hyz)
  have h₁ : (3*x)/3 = x := by ring
  have h₂ : (3*x)/3+(2*(y-x))/2 = y := by ring
  have h₃ : (3*x)/3+(2*(y-x))/2+(z-y) = z := by ring
  have h₄ : 3*x+2*(y-x)+(z-y) = 1 := by linarith
  rw [h₃,h₂,h₁,h₄,one_pow] at h
  exact h

theorem halfTurnSquare_bound (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hsum : x+y+z = 1) : halfTurnSquare x y z ≤ 1/640000 := by
  wlog hxy : x ≤ y generalizing x y z
  · rw [swap_first]
    exact this y x z hy hx hz (by linarith) (le_of_not_ge hxy)
  by_cases hyz : y ≤ z
  · exact ordered_bound x y z hx hxy hyz hsum
  by_cases hxz : x ≤ z
  · rw [swap_last]
    exact ordered_bound x z y hx hxz (le_of_not_ge hyz) (by linarith)
  · rw [rotate]
    exact ordered_bound z x y hz (le_of_not_ge hxz) hxy (by linarith)

theorem scaled_halfTurnSquare_bound (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hsum : x+y+z = 1) : (729/2)^2 * halfTurnSquare x y z ≤ 21/100 := by
  have h := halfTurnSquare_bound x y z hx hy hz hsum
  linarith

private def entryPower (a b c : ℕ) : SquarePoly := X 0^a * X 1^b * X 2^c

private theorem entryPower_moment (a b c : ℕ) :
    moment true (entryPower a b c) =
      ((oddProduct a : ℂ) * oddProduct b * oddProduct c) / oddProduct (a+b+c+1) := by
  let m : Fin 3 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c
  have he : entryPower a b c = monomial m 1 := by
    simp [entryPower,m,X_pow_eq_monomial,monomial_mul_monomial]
  have hd : m.degree = a+b+c := by rw [Finsupp.degree_eq_sum,Fin.sum_univ_three]; simp [m]
  rw [he,moment_monomial,hd]
  simp [momentWeight,m,Fin.prod_univ_three,mul_assoc]

private theorem moment_const_mul (c : ℂ) (p : SquarePoly) :
    moment true (C c*p) = c*moment true p := by rw [C_mul',map_smul,smul_eq_mul]

theorem halfTurnMoment : moment true halfTurnPoly = (1/9699690 : ℂ) := by
  have h : X 0*X 1*X 2*((X 0-X 1)*(X 0-X 2)*(X 1-X 2))^2 =
      entryPower 1 3 5
      - C (2 : ℂ) * entryPower 1 4 4
      + entryPower 1 5 3
      - C (2 : ℂ) * entryPower 2 2 5
      + C (2 : ℂ) * entryPower 2 3 4
      + C (2 : ℂ) * entryPower 2 4 3
      - C (2 : ℂ) * entryPower 2 5 2
      + entryPower 3 1 5
      + C (2 : ℂ) * entryPower 3 2 4
      - C (6 : ℂ) * entryPower 3 3 3
      + C (2 : ℂ) * entryPower 3 4 2
      + entryPower 3 5 1
      - C (2 : ℂ) * entryPower 4 1 4
      + C (2 : ℂ) * entryPower 4 2 3
      + C (2 : ℂ) * entryPower 4 3 2
      - C (2 : ℂ) * entryPower 4 4 1
      + entryPower 5 1 3
      - C (2 : ℂ) * entryPower 5 2 2
      + entryPower 5 3 1 := by
    unfold entryPower
    simp only [map_ofNat]
    ring
  unfold halfTurnPoly
  rw [h]
  simp only [map_add,map_sub,moment_const_mul,entryPower_moment]
  norm_num [oddProduct,Nat.doubleFactorial]

end TP144.Qu.Octahedral

#print axioms TP144.Qu.Octahedral.scaled_halfTurnSquare_bound
#print axioms TP144.Qu.Octahedral.halfTurnMoment

