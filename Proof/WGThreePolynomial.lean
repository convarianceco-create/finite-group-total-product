module

public import Proof.WGPolynomial
public import Proof.ThreeRecurrence

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The combined principal-minor polynomial of Appendix C in degree three. -/

noncomputable section
open Finset MvPolynomial

namespace TotalProduct.Fock.Three

abbrev Entries := Fin 3 × Fin 3

/-- The two ordered entries of a mixed quadratic monomial share its coefficient. -/
private def pair (p q x y : Entries) : ℝ :=
  if (x = p ∧ y = q) ∨ (x = q ∧ y = p) then 1 / 2 else 0

private def quadratic (c₁ c₂ : ℝ) (x y : Entries) : ℝ :=
  (if x = (0, 0) ∧ y = (0, 0) then 1 - c₁ else 0)
    + (c₂ - c₁) * (pair (0, 0) (1, 1) x y + pair (0, 0) (2, 2) x y)
    + c₂ * (pair (1, 1) (2, 2) x y - pair (1, 2) (2, 1) x y
      - pair (0, 1) (1, 0) x y - pair (0, 2) (2, 0) x y)

/-- Ordered tensor for `a² - c₁ a tr(B) + c₂ e₂(B)` with `a = B 0 0`. -/
def tensor (c₁ c₂ : ℝ) (i : Fin 2 → Entries) : ℂ := quadratic c₁ c₂ (i 0) (i 1)

/-- The specialization of the paper's `F` to `r = 2` and `c₃ = 0`. -/
def weight (c₁ c₂ : ℝ) : ℝ := (1 - c₁)^2 + (c₁ - c₂)^2 + 2 * c₂^2

theorem tensor_norm_sq (c₁ c₂ : ℝ) : ∑ i, ‖tensor c₁ c₂ i‖^2 = weight c₁ c₂ := by
  calc
    _ = ∑ x : Entries × Entries, (quadratic c₁ c₂ x.1 x.2)^2 := by
      apply Fintype.sum_equiv (finTwoArrowEquiv Entries)
      intro i
      exact (congrArg (fun t : ℝ => t^2) (Complex.norm_real _)).trans (sq_abs _)
    _ = _ := by
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, quadratic, pair, weight]
      ring

variable {G : Type*} [Fintype G]

/-- The matrix of linear forms substituted for the entries of the polynomial. -/
def pencil (L : Entries → G → ℂ) : Matrix (Fin 3) (Fin 3) (MvPolynomial G ℂ) :=
  fun i j => ∑ g, C (L (i, j) g) * X g

/-- The tensor reproduces the combined principal-minor polynomial under substitution. -/
theorem poly_tensor (L : Entries → G → ℂ) (c₁ c₂ : ℝ) :
    let B := pencil L
    poly L (tensor c₁ c₂) =
      B 0 0 ^ 2 - C (c₁ : ℂ) * B 0 0 * B.trace + C (c₂ : ℂ) * Polar.Three.sec B := by
  dsimp only
  calc
    _ = ∑ x : Entries × Entries, C (quadratic c₁ c₂ x.1 x.2 : ℂ) *
        pencil L x.1.1 x.1.2 * pencil L x.2.1 x.2.2 := by
      unfold poly
      apply Fintype.sum_equiv (finTwoArrowEquiv Entries)
      intro i
      rw [Fin.prod_univ_two, mul_assoc]
      rfl
    _ = _ := by
      set B := pencil L
      have half : C ((2 : ℂ)⁻¹) * 2 = (1 : MvPolynomial G ℂ) := by
        calc
          _ = C ((2 : ℂ)⁻¹ * 2) := by rw [map_mul, map_ofNat]
          _ = _ := by rw [inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), map_one]
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, quadratic, pair,
        Matrix.trace, Polar.Three.sec, Polar.Three.minor]
      linear_combination
        ((C (c₂ : ℂ) - C (c₁ : ℂ)) * B 0 0 * (B 1 1 + B 2 2) + C (c₂ : ℂ) *
          (B 1 1 * B 2 2 - B 1 2 * B 2 1 - B 0 1 * B 1 0 - B 0 2 * B 2 0)) * half

end TotalProduct.Fock.Three

namespace TotalProduct.Irrep

open Fock.Three

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (X : Irrep G)

/-- Appendix C's pointwise polynomial estimate for degree three, with the
paper's falling-factorial weights and any choice of scalar letters to remove. -/
theorem three_minor_coefficient_bound (hd : X.d = 3)
    (F : Finset G) (hf : ∀ g ∈ F, ∃ z : ℂ, X.ρ g = z • (1 : Module.End ℂ X.V))
    (hm : 2 ≤ Fᶜ.card) (b : Fin 3 → X.V)
    (hb : ∀ i j, X.aver (b i) (b j) = if i = j then 1 else 0) :
    let m := Fᶜ.card
    let c₁ : ℝ := (2 / 3) * (m : ℝ) / (m + 2 : ℝ)
    let c₂ : ℝ := (1 / 3) * (m : ℝ) * (m - 1 : ℝ) / ((m + 2 : ℝ) * (m + 1 : ℝ))
    let B := pencil (X.entry b)
    let P := B 0 0 ^ 2 - C (c₁ : ℂ) * B 0 0 * B.trace + C (c₂ : ℂ) * Polar.Three.sec B
    m.descFactorial 2 * (‖(P * B 0 0 ^ (m - 2)).coeff (Fock.idx Fᶜ)‖ / (m.factorial : ℝ)) ^ 2 ≤
      ((Fintype.card G : ℝ) / 3)^2 * weight c₁ c₂ *
        (((Fintype.card G : ℝ) / 3 - F.card) / m) ^ (m - 2) := by
  intro m c₁ c₂ B P
  have hu : b 0 ≠ 0 := by
    intro hz
    simpa [hz] using hb 0 0
  have h := X.normalized_bound (b 0) hu F hf 2 hm b hb (tensor c₁ c₂)
  dsimp only at h
  rw [poly_tensor, tensor_norm_sq, hd, X.overlap_eq_entry b hb 0] at h
  simpa only [smul_eq_C_mul, P, B, pencil, Nat.cast_ofNat] using h

end TotalProduct.Irrep

#print axioms TotalProduct.Fock.Three.tensor_norm_sq
#print axioms TotalProduct.Fock.Three.poly_tensor
#print axioms TotalProduct.Irrep.three_minor_coefficient_bound
