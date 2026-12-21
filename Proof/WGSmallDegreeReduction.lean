module

public import Proof.WGRotationConjugationBias
public import Proof.WGKleinProjective
public import Proof.WGRemainingEstimates

@[expose] public section

/-! Unresolved low-degree comparisons, after the Klein and rotation reductions. -/

namespace TotalProduct
open TensorTest

structure SmallDegreeEstimates (G : Type*) [Group G] [Fintype G] [DecidableEq G] : Prop where
  ordinaryTwo : ∀ Y : Irrep G, ¬ Tetra Y → Y.d = 2 →
    Nat.card (G ⧸ Y.scalarSubgroup) ≠ 4 → Fintype.card G ≠ 36 → load Y ≤ 2005/1000
  thirtysixTwo : Fintype.card G = 36 → ∀ Y : Irrep G, ¬ Tetra Y → Y.d = 2 →
    Nat.card (G ⧸ Y.scalarSubgroup) ≠ 4 → load Y ≤ 1710/1000
  smallThree : Fintype.card G < 36 → Fintype.card G ≠ 27 →
    ∀ Y : Irrep G, Y.d = 3 →
      (¬ ∃ F : Finset G, F.card = 3 ∧
        ∀ g ∈ F, ∃ z : ℂ, Y.ρ g = z • (1 : Module.End ℂ Y.V)) →
      load Y ≤ 2005/1000
  exceptional : ∀ Y : Irrep G, Tetra Y → Nat.card (G ⧸ Y.scalarSubgroup) ≠ 4 →
    load Y ≤ 2 * halfCap (Fintype.card G)
  noncriticalTwo : (∃ X : Irrep G, Tetra X) → ∀ Y : Irrep G, Y.d = 2 → ¬ Tetra Y →
    Nat.card (G ⧸ Y.scalarSubgroup) ≠ 4 → load Y ≤ 2

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem estimates_of_small_degree_and_grid (h : SmallDegreeEstimates G)
    (hv : TP144.Rot.RotationGridChecks) : Estimates G := by
  apply estimates_of_remaining
  refine ⟨?_, ?_, h.smallThree, ?_, ?_, ?_⟩
  · intro Y ht hd hn
    by_cases h₄ : Nat.card (G ⧸ Y.scalarSubgroup) = 4
    · linarith [Klein.load_lt_two_of_projective_card_four Y hd h₄]
    · exact h.ordinaryTwo Y ht hd h₄ hn
  · intro hn Y ht hd
    by_cases h₄ : Nat.card (G ⧸ Y.scalarSubgroup) = 4
    · rw [Klein.load_eq_zero_order36_of_projective_card_four Y hd h₄ hn]
      norm_num
    · exact h.thirtysixTwo hn Y ht hd h₄
  · intro Y ht
    exact h.exceptional Y ht (fun h₄ => Klein.not_tetra_of_projective_card_four Y h₄ ht)
  · intro hx Y hd ht
    by_cases h₄ : Nat.card (G ⧸ Y.scalarSubgroup) = 4
    · exact (Klein.load_lt_two_of_projective_card_four Y hd h₄).le
    · exact h.noncriticalTwo hx Y hd ht h₄
  · rintro ⟨X,hX⟩ hc _ hne Y hd
    exact TP144.Rot.rotation_of_grid_checks hv X Y hX hc hne hd

theorem full_conditional_of_small_degree_and_grid (h : SmallDegreeEstimates G)
    (hv : TP144.Rot.RotationGridChecks) (s : TP144.SpinIntegerCheck) (r : TP144.RotIntegerCheck) :
    Upper G ∧ (Tight G ↔ TP144.Candidate G) ∧
      (Fintype.card G ≠ 144 → score G < 2021551/1000000) :=
  full_conditional (estimates_of_small_degree_and_grid h hv) s r

end TotalProduct

#print axioms TotalProduct.estimates_of_small_degree_and_grid
#print axioms TotalProduct.full_conditional_of_small_degree_and_grid
