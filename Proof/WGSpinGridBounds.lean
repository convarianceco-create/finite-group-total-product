module

public import Proof.WGSpinProjectiveKlein
public import Proof.WGGlobalDegreeReduction
public import Proof.SpinCertified

@[expose] public section

/-! The spin comparisons through order 144, with the integer checks explicit. -/
namespace TP144.Qu

def SpinGridChecks : Prop := ∀ r : ℕ, 1 ≤ r → r ≤ 6 → spinRowCheck r

private theorem abs_reorder (z : ℤ) (a d k b f : ℕ)
    (h : z * (d : ℤ) * 3^k = (2 : ℤ)^b * (2*a) * (2*f)) :
    3^k * z.natAbs * d ≤ (2*a) * (2^b * (2*f)) := by
  have he := congrArg Int.natAbs h
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
    show (2 : ℤ).natAbs = 2 from rfl, show (3 : ℤ).natAbs = 3 from rfl] at he
  rw [mul_rotate (3^k) z.natAbs d, he, mul_comm (2^b) (2*a), mul_assoc]

open FiniteChecks in
theorem spinRowCheck144_of_check (h : SpinIntegerCheck) : spinRowCheck 6 := by
  rw [spinRowCheck, show TotalProduct.row (24*6) = (a144,d144) from rfl]
  simp only [show 9*6 = 54 from rfl, show 2*6 = 12 from rfl, show 24*6 = 144 from rfl]
  exact ⟨row144.1, abs_reorder (Four.answer 12) a144 d144 54 144 (Nat.factorial 144) h⟩

end TP144.Qu

namespace TotalProduct
open TP144 TensorTest

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem spin_load_of_grid_checks (h : Qu.SpinGridChecks) (Y : Irrep G) (hy : Tetra Y)
    (hn : Fintype.card G ≤ 144)
    (himage : Nat.card (commutator G) = 8 ∨
      Nonempty ((G ⧸ Y.scalarSubgroup) ≃* alternatingGroup (Fin 4))) :
    load Y ≤ 2 * halfCap (Fintype.card G) := by
  obtain ⟨r, hr⟩ := (sizeFacts G).divides Y hy
  have hp : 0 < Fintype.card G := Fintype.card_pos
  have hrow := h r (by omega) (by omega)
  rcases himage with hcomm | ha
  · exact Qu.spin_load_of_row_check Y hy hcomm r hr hrow
  · obtain ⟨q, hq, hbias⟩ := Qu.norm_bias_eq_spin_answer_of_projective_alternating Y hy.1 ha
    have he : q = 2*r := by omega
    subst q
    rw [show 12*(2*r) = 24*r by omega] at hbias
    exact Qu.spin_load_of_answer_check Y r hr hbias hrow

theorem score_lt_quaternion_of_spin_grid (h : Qu.SpinGridChecks) (hv : Rot.RotationGridChecks)
    (X : Irrep G) (hx : Tetra X) (hc : Nat.card (commutator G) = 8)
    (hn : Fintype.card G < 144) : score G < 2021551/1000000 := by
  obtain ⟨ι, inst, R, _, hr⟩ := regular_decomp G
  have hs := (saturation_iff R hr hx).mpr hc
  have h₂ (Y : Irrep G) (hy : Tetra Y) :=
    spin_load_of_grid_checks h Y hy hn.le (Or.inl hc)
  have h₃ (Y : Irrep G) (hy : Y.d = 3) :=
    Rot.rotation_of_grid_checks hv X Y hx hc hn.ne hy
  have hb := bound_saturated R hr X hx hs h₂ h₃
  exact hb.trans_lt (row_save ((sizeFacts G).divides X hx) hn.ne)

theorem global_degree_estimates_of_spin_grid (h : Qu.SpinGridChecks)
    (ordinary : ∀ Y : Irrep G, ¬ Tetra Y → Y.d = 2 →
      Nat.card (G ⧸ Y.scalarSubgroup) ≠ 4 → 4 ∣ Fintype.card G → load Y ≤ 2005/1000)
    (exceptional : ∀ Y : Irrep G, Tetra Y → Fintype.card G ≠ 24 →
      (144 < Fintype.card G ∨ (Nat.card (commutator G) ≠ 8 ∧
        ¬ Nonempty ((G ⧸ Y.scalarSubgroup) ≃* alternatingGroup (Fin 4)))) →
      load Y ≤ 2 * halfCap (Fintype.card G)) : GlobalDegreeEstimates G := by
  refine ⟨ordinary, fun Y hy => ?_⟩
  by_cases h24 : Fintype.card G = 24
  · obtain ⟨ι, inst, R, _, hr⟩ := regular_decomp G
    have hc := sat_commutator hy R hr (mass24 R hr hy h24)
    exact spin_load_of_grid_checks h Y hy (by omega) (Or.inl hc)
  by_cases hn : Fintype.card G ≤ 144
  · by_cases hc : Nat.card (commutator G) = 8
    · exact spin_load_of_grid_checks h Y hy hn (Or.inl hc)
    by_cases ha : Nonempty ((G ⧸ Y.scalarSubgroup) ≃* alternatingGroup (Fin 4))
    · exact spin_load_of_grid_checks h Y hy hn (Or.inr ha)
    · exact exceptional Y hy h24 (Or.inr ⟨hc, ha⟩)
  · exact exceptional Y hy h24 (Or.inl (by omega))

end TotalProduct

#print axioms TP144.Qu.spinRowCheck144_of_check
#print axioms TotalProduct.spin_load_of_grid_checks
#print axioms TotalProduct.score_lt_quaternion_of_spin_grid
#print axioms TotalProduct.global_degree_estimates_of_spin_grid
