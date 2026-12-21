module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! A polynomial matrix identity over ℂ can be checked on Hermitian matrices.
This permits using the Hermitian spectral theorem in polynomial identities. -/

noncomputable section
open MvPolynomial
open scoped ComplexConjugate

namespace TotalProduct

variable {ι : Type*}

private abbrev Entries (ι : Type*) := ι × ι

private def hermitianChart (z : Entries ι ⊕ Entries ι → ℂ) : Matrix ι ι ℂ :=
  fun i j => z (.inl (i,j)) + z (.inl (j,i)) + Complex.I * (z (.inr (i,j)) - z (.inr (j,i)))

private theorem chart_isHermitian (x : Entries ι ⊕ Entries ι → ℝ) :
    (hermitianChart (fun i => (x i : ℂ))).IsHermitian := by
  ext i j : 1
  simp only [Matrix.conjTranspose_apply, hermitianChart, Complex.star_def, map_add, map_mul,
    map_sub, Complex.conj_ofReal, Complex.conj_I]
  ring

private theorem chart_surjective : Function.Surjective (hermitianChart (ι := ι)) := by
  intro B
  refine ⟨Sum.elim (fun ij => B ij.1 ij.2 / 2) (fun ij => B ij.1 ij.2 / (2*Complex.I)), ?_⟩
  ext i j : 1
  dsimp [hermitianChart]
  field_simp [Complex.I_ne_zero]
  ring

/-- Equality on every Hermitian matrix implies equality as polynomials in the entries. -/
theorem polynomial_eq_of_eval_hermitian (p q : MvPolynomial (Entries ι) ℂ)
    (h : ∀ B : Matrix ι ι ℂ, B.IsHermitian → eval (fun ij => B ij.1 ij.2) p = eval (fun ij => B ij.1 ij.2) q) :
    p = q := by
  let T : Entries ι → MvPolynomial (Entries ι ⊕ Entries ι) ℂ :=
    fun ij => X (.inl ij) + X (.inl (ij.2,ij.1)) + C Complex.I * (X (.inr ij) - X (.inr (ij.2,ij.1)))
  have hcomp (z : Entries ι ⊕ Entries ι → ℂ) (f : MvPolynomial (Entries ι) ℂ) :
      eval z (bind₁ T f) = eval (fun ij => hermitianChart z ij.1 ij.2) f := by
    change aeval z (bind₁ T f) = aeval (fun ij => hermitianChart z ij.1 ij.2) f
    rw [aeval_bind₁]
    simp [T, hermitianChart]
  have heq : bind₁ T p = bind₁ T q := by
    apply MvPolynomial.funext_set (fun _ => Set.range Complex.ofReal)
      (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
    intro z hz
    choose x hx using fun i => hz i (Set.mem_univ i)
    rw [hcomp, hcomp]
    have he : (fun i => (x i : ℂ)) = z := funext hx
    rw [← he]
    exact h _ (chart_isHermitian x)
  apply MvPolynomial.funext
  intro x
  obtain ⟨z, hz⟩ := chart_surjective (fun i j => x (i,j))
  have hy := congrArg (eval z) heq
  simpa only [hcomp, hz, Prod.mk.eta] using hy

end TotalProduct

#print axioms TotalProduct.polynomial_eq_of_eval_hermitian
