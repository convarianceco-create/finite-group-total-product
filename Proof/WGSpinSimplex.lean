module

public import Proof.WGSpinMoments
public import Mathlib.Algebra.MvPolynomial.Monad

@[expose] public section

/-! The normalized square moments factor through the plane `x + y + z = 1`. -/
noncomputable section
namespace TP144.Qu
open MvPolynomial Finset

def simplexSubst : SquarePoly →ₐ[ℂ] SquarePoly := bind₁ ![X 0, X 1, 1-X 0-X 1]

@[simp] theorem simplexSubst_X_zero : simplexSubst (X 0) = X 0 := by simp [simplexSubst]
@[simp] theorem simplexSubst_X_one : simplexSubst (X 1) = X 1 := by simp [simplexSubst]
@[simp] theorem simplexSubst_X_two : simplexSubst (X 2) = 1 - X 0 - X 1 := by simp [simplexSubst]

private theorem simplexSubst_difference (p : SquarePoly) :
    ∃ q, p - simplexSubst p = (sumCoordinates - 1) * q := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp [simplexSubst]⟩
  | add p q hp hq =>
    obtain ⟨u, hu⟩ := hp
    obtain ⟨v, hv⟩ := hq
    refine ⟨u+v, ?_⟩
    rw [map_add, mul_add, ← hu, ← hv]
    ring
  | mul_X p i hp =>
    obtain ⟨u, hu⟩ := hp
    have hi : ∃ v, X i - simplexSubst (X i) = (sumCoordinates - 1) * v := by
      fin_cases i
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
      · refine ⟨1, ?_⟩
        change X 2 - simplexSubst (X 2) = _
        rw [simplexSubst_X_two, mul_one, sumCoordinates, Fin.sum_univ_three]
        ring
    obtain ⟨v, hv⟩ := hi
    refine ⟨u * X i + simplexSubst p * v, ?_⟩
    calc
      _ = (p - simplexSubst p) * X i + simplexSubst p * (X i - simplexSubst (X i)) := by
        rw [map_mul]
        ring
      _ = _ := by rw [hu, hv]; ring

theorem moment_simplexSubst (p : SquarePoly) : moment true p = moment true (simplexSubst p) := by
  obtain ⟨q, hq⟩ := simplexSubst_difference p
  have h := congrArg (moment true) hq
  rw [map_sub, sub_mul, one_mul, map_sub, moment_sumCoordinates_mul, sub_self] at h
  exact sub_eq_zero.mp h

def triple : SquarePoly := X 0 * X 1 * X 2

def pairwise : SquarePoly := X 0 * X 1 + X 0 * X 2 + X 1 * X 2

theorem triple_homogeneous : triple.IsHomogeneous 3 :=
  ((isHomogeneous_X ℂ (0 : Fin 3)).mul (isHomogeneous_X ℂ 1)).mul (isHomogeneous_X ℂ 2)

theorem pairwise_homogeneous : pairwise.IsHomogeneous 2 :=
  (((isHomogeneous_X ℂ (0 : Fin 3)).mul (isHomogeneous_X ℂ 1)).add
    ((isHomogeneous_X ℂ (0 : Fin 3)).mul (isHomogeneous_X ℂ 2))).add
      ((isHomogeneous_X ℂ (1 : Fin 3)).mul (isHomogeneous_X ℂ 2))

end TP144.Qu

#print axioms TP144.Qu.moment_simplexSubst
