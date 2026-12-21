module

public import Proof.WGDihedralLarge
public import Proof.WGProjectiveGlobal

@[expose] public section

/-! The complete projective dihedral estimate and its use in the global reduction. -/
namespace TotalProduct
open Dihedral TP144

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem load_le_of_projective_dihedral (X : Irrep G) (hd : X.d = 2)
    {m : ℕ} (hm : 3 ≤ m) (h : Nonempty ((G ⧸ X.scalarSubgroup) ≃* DihedralGroup m)) :
    load X ≤ if 24 ≤ Fintype.card G then 1710/1000 else 2005/1000 := by
  let : NeZero m := ⟨by omega⟩
  rcases load_eq_radial_of_projective_dihedral X hd hm h with hz | ⟨r,hr,hn,hload⟩
  · rw [hz]
    split <;> norm_num
  rw [hload]
  by_cases h₃ : m = 3
  · subst m
    by_cases h24 : 24 ≤ Fintype.card G
    · rw [ite_eq_left h24]
      exact dihedral_three_large r (by omega)
    · rw [ite_eq_right h24, show r = 1 by omega]
      exact dihedral_three_small
  · have hb := dihedral_large_m m r (by omega) hr
    split <;> linarith

theorem estimates_of_nondihedral_projective_bound
    (remaining : ∀ Y : Irrep G, Y.d = 2 → Nat.card (G ⧸ Y.scalarSubgroup) ≠ 4 →
      ¬ Nonempty ((G ⧸ Y.scalarSubgroup) ≃* alternatingGroup (Fin 4)) →
      (∀ m : ℕ, 3 ≤ m → ¬ Nonempty ((G ⧸ Y.scalarSubgroup) ≃* DihedralGroup m)) →
      4 ∣ Fintype.card G → load Y ≤ if 24 ≤ Fintype.card G then 1710/1000 else 2005/1000) : Estimates G := by
  apply estimates_of_remaining_projective_bound
  intro Y hd hK hA h4
  by_cases he : ∃ m : ℕ, 3 ≤ m ∧ Nonempty ((G ⧸ Y.scalarSubgroup) ≃* DihedralGroup m)
  · obtain ⟨m,hm,he⟩ := he
    exact load_le_of_projective_dihedral Y hd hm he
  · exact remaining Y hd hK hA (fun m hm he' => he ⟨m,hm,he'⟩) h4

theorem global_of_nondihedral_projective_bound
    (remaining : ∀ Y : Irrep G, Y.d = 2 → Nat.card (G ⧸ Y.scalarSubgroup) ≠ 4 →
      ¬ Nonempty ((G ⧸ Y.scalarSubgroup) ≃* alternatingGroup (Fin 4)) →
      (∀ m : ℕ, 3 ≤ m → ¬ Nonempty ((G ⧸ Y.scalarSubgroup) ≃* DihedralGroup m)) →
      4 ∣ Fintype.card G → load Y ≤ 2005/1000) :
    (3 : ℝ) ^ (3 * Fintype.card G) * D G ^ 8 ≤ Cstar ^ 8 ∧
    (score G = Cstar ↔ ∃ c t : Bool, Nonempty (G ≃* W c t)) ∧
    (Fintype.card G ≠ 144 → score G < 2021551/1000000) := by
  apply global_of_remaining_projective_bound
  intro Y hd hK hA h4
  by_cases he : ∃ m : ℕ, 3 ≤ m ∧ Nonempty ((G ⧸ Y.scalarSubgroup) ≃* DihedralGroup m)
  · obtain ⟨m,hm,he⟩ := he
    have hb := load_le_of_projective_dihedral Y hd hm he
    split_ifs at hb <;> linarith
  · exact remaining Y hd hK hA (fun m hm he' => he ⟨m,hm,he'⟩) h4

end TotalProduct

#print axioms TotalProduct.load_le_of_projective_dihedral
#print axioms TotalProduct.estimates_of_nondihedral_projective_bound
#print axioms TotalProduct.global_of_nondihedral_projective_bound

