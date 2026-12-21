module

public import Proof.WGDihedralProjective
public import Mathlib.FieldTheory.KummerExtension

@[expose] public section

/-! The product of a full dihedral alphabet consists of two binary forms. -/
noncomputable section
namespace TotalProduct.Dihedral
open MvPolynomial Polar Finset DihedralGroup

abbrev Forms := MvPolynomial (Fin 2 × Fin 2) ℂ

/-- The rotation block uses the two diagonal entries and the reflection block the
two off-diagonal entries. -/
def blocks (m q : ℕ) : Forms :=
  (X (0,0)^m - (-X (1,1))^m)^q * (X (0,1)^m - (-X (1,0))^m)^q

private theorem root_product {m : ℕ} [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (x y : Forms) :
    (∏ j : ZMod m, (x + C (ζ^j.val) * y)) = x^m - (-y)^m := by
  have hζ' : IsPrimitiveRoot (C ζ : Forms) m := hζ.map_of_injective (MvPolynomial.C_injective _ _)
  have hp := X_pow_sub_C_eq_prod hζ'
    (NeZero.pos m) (rfl : (-y)^m = (-y)^m)
  have he := congrArg (Polynomial.eval x) hp
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod, ← map_pow, mul_neg, sub_neg_eq_add] at he
  rw [he, ← Fin.prod_univ_eq_prod_range]
  exact (Fintype.prod_equiv (ZMod.finEquiv m).toEquiv
    (fun j : Fin m => x + C (ζ^j.val) * y) (fun j : ZMod m => x + C (ζ^j.val) * y)
    (fun j => by
      cases m with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ m => rfl)).symm

theorem letter_product {m : ℕ} [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (q : ℕ) :
    (∏ k : DihedralGroup m, letterForm (letter ζ k)^q) = blocks m q := by
  rw [prod_pow]
  have h := Fintype.prod_equiv (DihedralGroup.equivSum (n := m))
    (fun k => letterForm (letter ζ k)) (Sum.elim (fun j => letterForm (letter ζ (r j)))
      (fun j => letterForm (letter ζ (sr j)))) (fun k => by cases k <;> rfl)
  rw [h, Fintype.prod_sum_type]
  have hr (j : ZMod m) : letterForm (letter ζ (r j)) =
      X (0,0) + C (ζ^j.val) * X (1,1) := by
    simp [letterForm, Fintype.sum_prod_type, Fin.sum_univ_two, letter]
  have hs (j : ZMod m) : letterForm (letter ζ (sr j)) =
      X (0,1) + C (ζ^(-j).val) * X (1,0) := by
    simp [letterForm, Fintype.sum_prod_type, Fin.sum_univ_two, letter]
  simp only [Sum.elim_inl, Sum.elim_inr, hr, hs]
  have hn : (∏ j : ZMod m, (X (0,1) + C (ζ^(-j).val) * X (1,0) : Forms)) =
      ∏ j : ZMod m, (X (0,1) + C (ζ^j.val) * X (1,0) : Forms) :=
    Fintype.prod_equiv (Equiv.neg (ZMod m)) _ _ (fun j => rfl)
  rw [hn, root_product hζ, root_product hζ, mul_pow]
  rfl

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The actual norm of the bias depends only on the size and multiplicity of the
projective dihedral alphabet, through a trace pairing with integer coefficients. -/
theorem norm_bias_eq_blocks_of_projective_dihedral (X : Irrep G) (hd : X.d = 2)
    {m : ℕ} [NeZero m] (hm : 3 ≤ m) (h : Nonempty ((G ⧸ X.scalarSubgroup) ≃* DihedralGroup m)) :
    ∃ q : ℕ, 0 < q ∧ Fintype.card G = 2*m*q ∧
      ‖X.bias‖ = ‖pair (Matrix.trace ((entryVars (Fin 2) ℂ)^(2*m*q))) (blocks m q)‖ /
        (2 * ((2*m*q).factorial : ℝ)) := by
  obtain ⟨q,ζ,hq,hζ,hn,hpair⟩ := norm_bias_eq_pair_of_projective_dihedral X hd hm h
  exact ⟨q,hq,hn,(letter_product hζ q) ▸ hpair⟩

end TotalProduct.Dihedral

#print axioms TotalProduct.Dihedral.letter_product
#print axioms TotalProduct.Dihedral.norm_bias_eq_blocks_of_projective_dihedral

