import WGSpinSmallChecks
import WGGlobalDegreeReduction
import WGSpinProjectiveKlein

/-! The small quaternion rows and their contribution to the global comparison. -/
namespace TotalProduct
open TP144 TensorTest

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem spin_load_order24 (X : Irrep G) (hx : Tetra X) (hn : Fintype.card G = 24) :
    load X ≤ 2 * halfCap (Fintype.card G) := by
  obtain ⟨ι,inst,R,_,hr⟩ := regular_decomp G
  exact Qu.spin_load_of_row_check X hx (sat_commutator hx R hr (mass24 R hr hx hn)) 1 hn Qu.spinRowCheck24

theorem spin_load_order48_of_quaternion (X : Irrep G) (hx : Tetra X) (hn : Fintype.card G = 48)
    (hc : Nat.card (commutator G) = 8) : load X ≤ 2 * halfCap (Fintype.card G) :=
  Qu.spin_load_of_row_check X hx hc 2 hn Qu.spinRowCheck48

theorem score_lt_quaternion_order24_or48 (X : Irrep G) (hx : Tetra X)
    (hc : Nat.card (commutator G) = 8) (hn : Fintype.card G = 24 ∨ Fintype.card G = 48) :
    score G < 2021551/1000000 := by
  obtain ⟨ι,inst,R,_,hr⟩ := regular_decomp G
  have hs : 2 * tetraMass R = Fintype.card G := (saturation_iff R hr hx).mpr hc
  have hdv := (sizeFacts G).divides X hx
  have h₂ (Y : Irrep G) (hy : Tetra Y) : load Y ≤ 2 * halfCap (Fintype.card G) := by
    rcases hn with h | h
    · exact Qu.spin_load_of_row_check Y hy hc 1 h Qu.spinRowCheck24
    · exact spin_load_order48_of_quaternion Y hy h hc
  have h₃ (Y : Irrep G) (hy : Y.d = 3) : load Y ≤ thirdCap (Fintype.card G) := by
    rcases hn with h | h
    · simpa only [thirdCap, h, ite_true] using (Rot.rotation_order24 X Y hx hc h hy).le
    · exact (Rot.rotation_order48_or_72 X Y hx hc (Or.inl h) hy).le
  exact (bound_saturated R hr X hx hs h₂ h₃).trans_lt (row_save hdv (by omega))

theorem spin_load_of_projective_alternating_order24_or48 (X : Irrep G) (hd : X.d = 2)
    (hA : Nonempty ((G ⧸ X.scalarSubgroup) ≃* alternatingGroup (Fin 4)))
    (hn : Fintype.card G = 24 ∨ Fintype.card G = 48) :
    load X ≤ 2 * halfCap (Fintype.card G) := by
  obtain ⟨q,hq,hb⟩ := Qu.norm_bias_eq_spin_answer_of_projective_alternating X hd hA
  rcases hn with h24 | h48
  · have he : q=2 := by omega
    subst q
    exact Qu.spin_load_of_answer_check X 1 h24 hb Qu.spinRowCheck24
  · have he : q=4 := by omega
    subst q
    exact Qu.spin_load_of_answer_check X 2 h48 hb Qu.spinRowCheck48

theorem score_lt_order24_of_tetra (X : Irrep G) (hx : Tetra X) (hn : Fintype.card G = 24) :
    score G < 2021551/1000000 := by
  obtain ⟨ι,inst,R,_,hr⟩ := regular_decomp G
  exact score_lt_quaternion_order24_or48 X hx (sat_commutator hx R hr (mass24 R hr hx hn)) (Or.inl hn)

theorem global_degree_estimates_of_small_spin_rows
    (hOrd : ∀ Y : Irrep G, ¬ Tetra Y → Y.d = 2 →
      Nat.card (G ⧸ Y.scalarSubgroup) ≠ 4 → 4 ∣ Fintype.card G → load Y ≤ 2005/1000)
    (hExc : ∀ Y : Irrep G, Tetra Y → Fintype.card G ≠ 24 →
       (Fintype.card G ≠ 48 ∨ (Nat.card (commutator G) ≠ 8 ∧
        ¬ Nonempty ((G ⧸ Y.scalarSubgroup) ≃* alternatingGroup (Fin 4)))) →
        load Y ≤ 2 * halfCap (Fintype.card G)) :
    GlobalDegreeEstimates G := by
  refine ⟨hOrd, fun Y hy => ?_⟩
  by_cases h24 : Fintype.card G = 24
  · exact spin_load_order24 Y hy h24
  by_cases h48 : Fintype.card G = 48
  · by_cases hc : Nat.card (commutator G) = 8
    · exact spin_load_order48_of_quaternion Y hy h48 hc
    · by_cases ha : Nonempty ((G ⧸ Y.scalarSubgroup) ≃* alternatingGroup (Fin 4))
      · exact spin_load_of_projective_alternating_order24_or48 Y hy.1 ha (Or.inr h48)
      · exact hExc Y hy h24 (Or.inr ⟨hc, ha⟩)
  · exact hExc Y hy h24 (Or.inl h48)

end TotalProduct

#print axioms TotalProduct.spin_load_order24
#print axioms TotalProduct.spin_load_order48_of_quaternion
#print axioms TotalProduct.score_lt_quaternion_order24_or48
#print axioms TotalProduct.global_degree_estimates_of_small_spin_rows

#print axioms TotalProduct.spin_load_of_projective_alternating_order24_or48
#print axioms TotalProduct.score_lt_order24_of_tetra
