module

public import Proof.WGProjectiveOrbitTwelve
public import Proof.WGProjectiveDihedralOrbit
public import Proof.WGDihedralComplete

@[expose] public section

/-! The remaining degree-two estimates have projective group order twenty-four or sixty. -/
namespace TotalProduct
open TP144
open scoped LinearAlgebra.Projectivization

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
theorem Irrep.order_of_remaining_projective (Y : Irrep G) (hd : Y.d = 2)
    (hK : Nat.card (G ⧸ Y.scalarSubgroup) ≠ 4)
    (hA : ¬ Nonempty ((G ⧸ Y.scalarSubgroup) ≃* alternatingGroup (Fin 4)))
    (hD : ∀ m : ℕ, 3 ≤ m → ¬ Nonempty ((G ⧸ Y.scalarSubgroup) ≃* DihedralGroup m)) :
    Nat.card (G ⧸ Y.scalarSubgroup) = 24 ∨ Nat.card (G ⧸ Y.scalarSubgroup) = 60 := by
  let : MulAction (G ⧸ Y.scalarSubgroup) (ℙ ℂ Y.V) := Y.projectiveLineAction
  have hn : 4 ≤ Nat.card (G ⧸ Y.scalarSubgroup) := by
    simpa only [hd,show 2^2 = (4:ℕ) by decide] using Y.degree_sq_le_projective_card
  have hshort (x : ℙ ℂ Y.V) : 2 < Nat.card (MulAction.orbit (G ⧸ Y.scalarSubgroup) x) := by
    by_contra! hx
    have h₁ := Y.projective_orbit_gt_one hd x
    obtain ⟨m,hm,he⟩ := Y.dihedral_of_projective_two_orbit hd x (by omega)
    exact hD m (by omega) he
  rcases Y.projective_order_or_short_orbit hd with ⟨x,hx⟩ | ⟨h,_⟩
  · exact False.elim ((not_le_of_gt (hshort x)) hx)
  · exact h.resolve_left fun h12 => hA (Y.alternating_of_projective_twelve hd h12 hshort)

theorem estimates_of_polyhedral_projective_bounds
    (remaining : ∀ Y : Irrep G, Y.d = 2 →
      (Nat.card (G ⧸ Y.scalarSubgroup) = 24 ∨ Nat.card (G ⧸ Y.scalarSubgroup) = 60) →
      (∀ m : ℕ, 3 ≤ m → ¬ Nonempty ((G ⧸ Y.scalarSubgroup) ≃* DihedralGroup m)) →
      load Y ≤ 1710/1000) : Estimates G := by
  apply estimates_of_nondihedral_projective_bound
  intro Y hd hK hA hD _
  have h := remaining Y hd (Y.order_of_remaining_projective hd hK hA hD) hD
  split <;> linarith

theorem global_of_polyhedral_projective_bounds
    (remaining : ∀ Y : Irrep G, Y.d = 2 →
      (Nat.card (G ⧸ Y.scalarSubgroup) = 24 ∨ Nat.card (G ⧸ Y.scalarSubgroup) = 60) →
      (∀ m : ℕ, 3 ≤ m → ¬ Nonempty ((G ⧸ Y.scalarSubgroup) ≃* DihedralGroup m)) →
      load Y ≤ 2005/1000) :
    (3 : ℝ) ^ (3 * Fintype.card G) * D G ^ 8 ≤ Cstar ^ 8 ∧
    (score G = Cstar ↔ ∃ c t : Bool, Nonempty (G ≃* W c t)) ∧
    (Fintype.card G ≠ 144 → score G < 2021551/1000000) := by
  apply global_of_nondihedral_projective_bound
  intro Y hd hK hA hD _
  exact remaining Y hd (Y.order_of_remaining_projective hd hK hA hD) hD

end TotalProduct

#print axioms TotalProduct.Irrep.order_of_remaining_projective
#print axioms TotalProduct.estimates_of_polyhedral_projective_bounds
#print axioms TotalProduct.global_of_polyhedral_projective_bounds

