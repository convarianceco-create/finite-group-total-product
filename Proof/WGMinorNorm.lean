module

public import Proof.WGMinorMonomial
public import Proof.WGPolynomialTensor

@[expose] public section

/-! Factorial norms for the monomial expansion of the combined principal minors. -/

noncomputable section
open Finset MvPolynomial

namespace TotalProduct.Fock

variable {J A : Type*} [Fintype J] [DecidableEq J]

/-- The factorial-weighted square norm appearing in the coefficient estimate. -/
def factorialNormSq (p : MvPolynomial J ℂ) : ℝ :=
  ∑ a ∈ p.support, (∏ i, ((a i).factorial : ℝ)) * ‖p.coeff a‖^2

theorem factorialNormSq_monomial_sum (S : Finset A) (e : A → J →₀ ℕ) (c : A → ℂ)
    (he : Set.InjOn e ↑S) :
    factorialNormSq (∑ a ∈ S, monomial (e a) (c a)) =
      ∑ a ∈ S, (∏ i, (((e a) i).factorial : ℝ)) * ‖c a‖^2 := by
  classical
  let p := ∑ a ∈ S, monomial (e a) (c a)
  have hcoeff (a : A) (ha : a ∈ S) : p.coeff (e a) = c a := by
    simp only [p, coeff_sum, coeff_monomial]
    rw [sum_eq_single_of_mem a ha]
    · simp
    · intro b hb hba
      exact ite_eq_right fun h => hba (he hb ha h)
  have hsupport : p.support ⊆ S.image e := by
    intro u hu
    by_contra hn
    apply mem_support_iff.mp hu
    simp only [p, coeff_sum, coeff_monomial]
    exact sum_eq_zero fun b hb => ite_eq_right fun h => hn (mem_image.mpr ⟨b, hb, h⟩)
  change factorialNormSq p = _
  unfold factorialNormSq
  rw [sum_subset hsupport (fun a _ ha => by rw [notMem_support_iff.mp ha, norm_zero, zero_pow (by decide), mul_zero]),
    sum_image he]
  exact sum_congr rfl fun a ha => by rw [hcoeff a ha]

end TotalProduct.Fock

namespace TotalProduct.Fock.MinorTerm

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A squarefree minor monomial, multiplied by a power of an entry it avoids,
has factorial weight equal to the factorial of that power. -/
theorem shifted_factorial (a : I × I) (T : MinorTerm I) (ha : a ∉ T.edges) (k : ℕ) :
    (∏ i, (((idx T.edges + Finsupp.single a k) i).factorial : ℝ)) = k.factorial := by
  rw [prod_eq_single a]
  · simp [idx_apply, ha]
  · intro b _ hba
    by_cases hb : b ∈ T.edges <;> simp [idx_apply, hb, hba]
  · simp

theorem shifted_norm (a : I × I)
    (S : Finset ({T : MinorTerm I // a ∉ T.edges} × ℕ))
    (c : ({T : MinorTerm I // a ∉ T.edges} × ℕ) → ℂ) :
    factorialNormSq (∑ z ∈ S, monomial (idx z.1.val.edges + Finsupp.single a z.2) (c z)) =
      ∑ z ∈ S, (z.2.factorial : ℝ) * ‖c z‖^2 := by
  rw [factorialNormSq_monomial_sum S _ _ (shifted_injective a).injOn]
  exact sum_congr rfl fun z _ => by rw [shifted_factorial a z.1.val z.1.property]

end TotalProduct.Fock.MinorTerm

#print axioms TotalProduct.Fock.factorialNormSq_monomial_sum
#print axioms TotalProduct.Fock.MinorTerm.shifted_norm
