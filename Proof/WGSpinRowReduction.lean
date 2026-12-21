module

public import Proof.WGSpinMomentTable
public import Proof.WGSpinProjectiveKlein
public import Proof.WGGlobalDegreeReduction

@[expose] public section

/-! The general quaternion and alternating branch reduces to one scalar tail estimate. -/
namespace TP144.Qu
open TotalProduct

def SpinRowsThrough960 : Prop := ∀ r : ℕ, 1 ≤ r → r ≤ 40 → spinRowCheck r

def TetraMomentTail : Prop := ∀ r : ℕ, 41 ≤ r → tetraHalfLoad r (tetraMoment r) ≤ 2018/1000

theorem spinRowCheck_of_tail (h : TetraMomentTail) (r : ℕ) (hr : 41 ≤ r) : spinRowCheck r := by
  have hrow := row_big (show 960 < 24*r by omega)
  apply spinRowCheck_of_tetraHalfLoad r (by omega)
  · rw [hrow]; decide
  · simpa only [hrow, Nat.cast_ofNat] using h r hr

theorem spinRowCheck_of_rows_and_tail (h : SpinRowsThrough960) (ht : TetraMomentTail)
    (r : ℕ) (hr : 1 ≤ r) : spinRowCheck r := by
  by_cases hn : r ≤ 40
  · exact h r hr hn
  · exact spinRowCheck_of_tail ht r (by omega)

end TP144.Qu

namespace TotalProduct
open TP144 TensorTest

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem spin_load_of_row (Y : Irrep G) (hy : Tetra Y) (r : ℕ) (hr : Fintype.card G = 24*r)
    (hrow : Qu.spinRowCheck r) (himage : Nat.card (commutator G) = 8 ∨
      Nonempty ((G ⧸ Y.scalarSubgroup) ≃* alternatingGroup (Fin 4))) :
    load Y ≤ 2 * halfCap (Fintype.card G) := by
  rcases himage with hcomm | ha
  · exact Qu.spin_load_of_row_check Y hy hcomm r hr hrow
  · obtain ⟨q, hq, hbias⟩ := Qu.norm_bias_eq_spin_answer_of_projective_alternating Y hy.1 ha
    have he : q = 2*r := by omega
    subst q
    rw [show 12*(2*r) = 24*r by omega] at hbias
    exact Qu.spin_load_of_answer_check Y r hr hbias hrow

theorem spin_load_through_960_of_rows (h : Qu.SpinRowsThrough960) (Y : Irrep G) (hy : Tetra Y)
    (hn : Fintype.card G ≤ 960) (himage : Nat.card (commutator G) = 8 ∨
      Nonempty ((G ⧸ Y.scalarSubgroup) ≃* alternatingGroup (Fin 4))) :
    load Y ≤ 2 * halfCap (Fintype.card G) := by
  obtain ⟨r, hr⟩ := (sizeFacts G).divides Y hy
  have hp : 0 < Fintype.card G := Fintype.card_pos
  exact spin_load_of_row Y hy r hr (h r (by omega) (by omega)) himage

theorem score_lt_quaternion_through_960_of_rows (h : Qu.SpinRowsThrough960) (hv : Rot.RotationGridChecks)
    (X : Irrep G) (hx : Tetra X) (hc : Nat.card (commutator G) = 8)
    (hn : Fintype.card G ≤ 960) (hne : Fintype.card G ≠ 144) : score G < 2021551/1000000 := by
  obtain ⟨ι, inst, R, _, hr⟩ := regular_decomp G
  have hs := (saturation_iff R hr hx).mpr hc
  have h₂ (Y : Irrep G) (hy : Tetra Y) := spin_load_through_960_of_rows h Y hy hn (Or.inl hc)
  have h₃ (Y : Irrep G) (hy : Y.d = 3) := Rot.rotation_of_grid_checks hv X Y hx hc hne hy
  exact (bound_saturated R hr X hx hs h₂ h₃).trans_lt (row_save ((sizeFacts G).divides X hx) hne)

theorem global_degree_estimates_of_tetra_moments (h : Qu.SpinRowsThrough960) (ht : Qu.TetraMomentTail)
    (ordinary : ∀ Y : Irrep G, ¬ Tetra Y → Y.d = 2 →
      Nat.card (G ⧸ Y.scalarSubgroup) ≠ 4 → 4 ∣ Fintype.card G → load Y ≤ 2005/1000)
    (other : ∀ Y : Irrep G, Tetra Y → Nat.card (commutator G) ≠ 8 →
      ¬ Nonempty ((G ⧸ Y.scalarSubgroup) ≃* alternatingGroup (Fin 4)) →
        load Y ≤ 2 * halfCap (Fintype.card G)) : GlobalDegreeEstimates G := by
  refine ⟨ordinary, fun Y hy => ?_⟩
  obtain ⟨r, hr⟩ := (sizeFacts G).divides Y hy
  have hp : 0 < Fintype.card G := Fintype.card_pos
  have hrow := Qu.spinRowCheck_of_rows_and_tail h ht r (by omega)
  by_cases hc : Nat.card (commutator G) = 8
  · exact spin_load_of_row Y hy r hr hrow (Or.inl hc)
  by_cases ha : Nonempty ((G ⧸ Y.scalarSubgroup) ≃* alternatingGroup (Fin 4))
  · exact spin_load_of_row Y hy r hr hrow (Or.inr ha)
  exact other Y hy hc ha

end TotalProduct

#print axioms TP144.Qu.spinRowCheck_of_tail
#print axioms TotalProduct.spin_load_through_960_of_rows
#print axioms TotalProduct.score_lt_quaternion_through_960_of_rows
#print axioms TotalProduct.global_degree_estimates_of_tetra_moments
