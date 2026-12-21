module

public import Proof.WGProjectiveTetra
public import Proof.WGSpinTetraComplete

@[expose] public section

/-! The remaining estimates can use the same class of projective quotients. -/
namespace TotalProduct
open TP144 TensorTest

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem spin_load_of_projective_alternating (Y : Irrep G) (hd : Y.d = 2)
    (ha : Nonempty ((G ⧸ Y.scalarSubgroup) ≃* alternatingGroup (Fin 4))) :
    load Y ≤ 2 * halfCap (Fintype.card G) :=
  spin_load_quaternion_or_alternating Y (tetra_of_projective_alternating Y hd ha) (Or.inr ha)

theorem global_degree_of_remaining_projective_bound
    (remaining : ∀ Y : Irrep G, Y.d = 2 → Nat.card (G ⧸ Y.scalarSubgroup) ≠ 4 →
      ¬ Nonempty ((G ⧸ Y.scalarSubgroup) ≃* alternatingGroup (Fin 4)) →
      4 ∣ Fintype.card G → load Y ≤ 2005/1000) : GlobalDegreeEstimates G := by
  apply global_degree_estimates_of_tetra_moments Qu.spinRowCheck_through_960 Qu.tetraMomentTail_proved
  · intro Y hnt hd h4 hdiv
    exact remaining Y hd h4 (fun ha => hnt (tetra_of_projective_alternating Y hd ha)) hdiv
  · intro Y ht _ ha
    have h24 := (sizeFacts G).divides Y ht
    have h4 := (by decide : 4 ∣ 24).trans h24
    have hne : Nat.card (G ⧸ Y.scalarSubgroup) ≠ 4 :=
      fun he => Klein.not_tetra_of_projective_card_four Y he ht
    have hcap := (halfCap_bounds h24).1
    exact (remaining Y ht.1 hne ha h4).trans (by linarith)

theorem global_of_remaining_projective_bound
    (remaining : ∀ Y : Irrep G, Y.d = 2 → Nat.card (G ⧸ Y.scalarSubgroup) ≠ 4 →
      ¬ Nonempty ((G ⧸ Y.scalarSubgroup) ≃* alternatingGroup (Fin 4)) →
      4 ∣ Fintype.card G → load Y ≤ 2005/1000) :
    (3 : ℝ) ^ (3 * Fintype.card G) * D G ^ 8 ≤ Cstar ^ 8 ∧
    (score G = Cstar ↔ ∃ c t : Bool, Nonempty (G ≃* W c t)) ∧
    (Fintype.card G ≠ 144 → score G < 2021551/1000000) :=
  global_of_global_degree (global_degree_of_remaining_projective_bound remaining)

theorem estimates_of_remaining_projective_bound
    (remaining : ∀ Y : Irrep G, Y.d = 2 → Nat.card (G ⧸ Y.scalarSubgroup) ≠ 4 →
      ¬ Nonempty ((G ⧸ Y.scalarSubgroup) ≃* alternatingGroup (Fin 4)) →
      4 ∣ Fintype.card G →
      load Y ≤ if 24 ≤ Fintype.card G then 1710/1000 else 2005/1000) : Estimates G := by
  apply estimates_of_global_degree_and_checks
    (global_degree_of_remaining_projective_bound fun Y hd hK hA h4 => by
      have h := remaining Y hd hK hA h4
      split_ifs at h <;> linarith)
  · intro h36 Y hnt hd hK
    have h := remaining Y hd hK (fun ha => hnt (tetra_of_projective_alternating Y hd ha))
      (h36 ▸ (by decide : 4 ∣ 36))
    simpa [h36] using h
  · rintro ⟨X,hX⟩ Y hd hnt hK
    have h24 := (sizeFacts G).divides X hX
    have hge : 24 ≤ Fintype.card G := Nat.le_of_dvd Fintype.card_pos h24
    have h := remaining Y hd hK (fun ha => hnt (tetra_of_projective_alternating Y hd ha))
      ((by decide : 4 ∣ 24).trans h24)
    rw [ite_eq_left hge] at h
    linarith
  · exact Rot.rotationGridChecksNative
  · exact Rot.Symmetric.symmetric_check_native

end TotalProduct

#print axioms TotalProduct.spin_load_of_projective_alternating
#print axioms TotalProduct.global_of_remaining_projective_bound
#print axioms TotalProduct.estimates_of_remaining_projective_bound

