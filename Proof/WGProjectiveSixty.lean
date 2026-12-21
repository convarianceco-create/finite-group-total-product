module

public import Proof.WGOctahedralComplete

@[expose] public section

/-! The remaining comparison at projective order sixty. -/
namespace TotalProduct
open TP144
open scoped LinearAlgebra.Projectivization

variable {G : Type*} [Group G] [Fintype G]

theorem Irrep.orders_of_projective_sixty (Y : Irrep G) (hd : Y.d = 2)
    (hn : Nat.card (G ⧸ Y.scalarSubgroup) = 60)
    (hD : ∀ m : ℕ, 3 ≤ m → ¬ Nonempty ((G ⧸ Y.scalarSubgroup) ≃* DihedralGroup m))
    (g : G ⧸ Y.scalarSubgroup) :
    orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 5 := by
  let K := G ⧸ Y.scalarSubgroup
  let : Fintype K := Fintype.ofFinite _
  let : MulAction K (ℙ ℂ Y.V) := Y.projectiveLineAction
  have h60 : Fintype.card K = 60 := Nat.card_eq_fintype_card.symm.trans hn
  rcases ProjectiveOrbits.order_or_short_orbit_with_orders
    (Y.projective_fixed_points_two hd) (by rw [h60]; decide) with ⟨x,hx⟩ | ⟨_,_,h⟩
  · have h₁ := Y.projective_orbit_gt_one hd x
    obtain ⟨m,hm,he⟩ := Y.dihedral_of_projective_two_orbit hd x (by omega)
    exact (hD m (by omega) he).elim
  · exact (h h60).1 g

variable [DecidableEq G]

theorem estimates_of_projective_sixty_bound
    (remaining : ∀ Y : Irrep G, Y.d = 2 → Nat.card (G ⧸ Y.scalarSubgroup) = 60 →
      (∀ m : ℕ, 3 ≤ m → ¬ Nonempty ((G ⧸ Y.scalarSubgroup) ≃* DihedralGroup m)) →
      load Y ≤ 1710/1000) : Estimates G := by
  apply estimates_of_polyhedral_projective_bounds
  rintro Y hd (h24 | h60) hD
  · exact (Qu.Octahedral.load_of_projective_order_twenty_four Y hd h24 hD).trans (by norm_num)
  · exact remaining Y hd h60 hD

theorem global_of_projective_sixty_bound
    (remaining : ∀ Y : Irrep G, Y.d = 2 → Nat.card (G ⧸ Y.scalarSubgroup) = 60 →
      (∀ m : ℕ, 3 ≤ m → ¬ Nonempty ((G ⧸ Y.scalarSubgroup) ≃* DihedralGroup m)) →
      load Y ≤ 2005/1000) :
    (3 : ℝ) ^ (3 * Fintype.card G) * D G ^ 8 ≤ Cstar ^ 8 ∧
    (score G = Cstar ↔ ∃ c t : Bool, Nonempty (G ≃* W c t)) ∧
    (Fintype.card G ≠ 144 → score G < 2021551/1000000) := by
  apply global_of_polyhedral_projective_bounds
  rintro Y hd (h24 | h60) hD
  · exact (Qu.Octahedral.load_of_projective_order_twenty_four Y hd h24 hD).trans (by norm_num)
  · exact remaining Y hd h60 hD

end TotalProduct

#print axioms TotalProduct.Irrep.orders_of_projective_sixty
#print axioms TotalProduct.estimates_of_projective_sixty_bound
#print axioms TotalProduct.global_of_projective_sixty_bound

