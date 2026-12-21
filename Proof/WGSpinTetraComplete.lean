module

public import Proof.WGSpinTetraTailEstimate
public import Proof.WGSpinGlobalNative

@[expose] public section

/-! All tetrahedral rows and the tail, applied to actual degree-two biases. -/
namespace TotalProduct
open TP144 TensorTest

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem spin_load_quaternion_or_alternating (Y : Irrep G) (hy : Tetra Y)
    (himage : Nat.card (commutator G) = 8 ∨
      Nonempty ((G ⧸ Y.scalarSubgroup) ≃* alternatingGroup (Fin 4))) :
    load Y ≤ 2 * halfCap (Fintype.card G) := by
  obtain ⟨r, hr⟩ := (sizeFacts G).divides Y hy
  have hp : 0 < Fintype.card G := Fintype.card_pos
  exact spin_load_of_row Y hy r hr
    (Qu.spinRowCheck_of_rows_and_tail Qu.spinRowCheck_through_960 Qu.tetraMomentTail_proved r (by omega)) himage

theorem score_lt_quaternion_off_144 (X : Irrep G) (hx : Tetra X)
    (hc : Nat.card (commutator G) = 8) (hne : Fintype.card G ≠ 144) : score G < 2021551/1000000 := by
  obtain ⟨ι, inst, R, _, hR⟩ := regular_decomp G
  have hsat := (saturation_iff R hR hx).mpr hc
  have h₂ (Y : Irrep G) (hy : Tetra Y) := spin_load_quaternion_or_alternating Y hy (Or.inl hc)
  have h₃ (Y : Irrep G) (hy : Y.d = 3) := Rot.rotation_estimate_native X Y hx hc hne hy
  exact (bound_saturated R hR X hx hsat h₂ h₃).trans_lt (row_save ((sizeFacts G).divides X hx) hne)

theorem global_of_two_projective_bounds
    (ordinary : ∀ Y : Irrep G, ¬ Tetra Y → Y.d = 2 →
      Nat.card (G ⧸ Y.scalarSubgroup) ≠ 4 → 4 ∣ Fintype.card G → load Y ≤ 2005/1000)
    (other : ∀ Y : Irrep G, Tetra Y → Nat.card (commutator G) ≠ 8 →
      ¬ Nonempty ((G ⧸ Y.scalarSubgroup) ≃* alternatingGroup (Fin 4)) →
        load Y ≤ 2 * halfCap (Fintype.card G)) :
    (3 : ℝ) ^ (3 * Fintype.card G) * D G ^ 8 ≤ Cstar ^ 8 ∧
    (score G = Cstar ↔ ∃ c t : Bool, Nonempty (G ≃* W c t)) ∧
    (Fintype.card G ≠ 144 → score G < 2021551/1000000) :=
  global_of_tetra_moments Qu.tetraMomentTail_proved ordinary other

theorem estimates_of_two_projective_bounds
    (ordinary : ∀ Y : Irrep G, ¬ Tetra Y → Y.d = 2 →
      Nat.card (G ⧸ Y.scalarSubgroup) ≠ 4 → 4 ∣ Fintype.card G → load Y ≤ 2005/1000)
    (other : ∀ Y : Irrep G, Tetra Y → Nat.card (commutator G) ≠ 8 →
      ¬ Nonempty ((G ⧸ Y.scalarSubgroup) ≃* alternatingGroup (Fin 4)) →
        load Y ≤ 2 * halfCap (Fintype.card G))
    (order36 : Fintype.card G = 36 → ∀ Y : Irrep G, ¬ Tetra Y → Y.d = 2 →
      Nat.card (G ⧸ Y.scalarSubgroup) ≠ 4 → load Y ≤ 1710/1000)
    (noncritical : (∃ X : Irrep G, Tetra X) → ∀ Y : Irrep G, Y.d = 2 → ¬ Tetra Y →
      Nat.card (G ⧸ Y.scalarSubgroup) ≠ 4 → load Y ≤ 2) : Estimates G :=
  estimates_of_global_degree_and_checks
    (global_degree_estimates_of_tetra_moments Qu.spinRowCheck_through_960 Qu.tetraMomentTail_proved ordinary other)
    order36 noncritical Rot.rotationGridChecksNative Rot.Symmetric.symmetric_check_native

end TotalProduct

#print axioms TotalProduct.spin_load_quaternion_or_alternating
#print axioms TotalProduct.score_lt_quaternion_off_144
#print axioms TotalProduct.global_of_two_projective_bounds
#print axioms TotalProduct.estimates_of_two_projective_bounds
