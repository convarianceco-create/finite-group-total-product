module

public import Proof.WGHigherDirections
public import Proof.WGProjectiveKernel
public import Proof.TensorExclusion

@[expose] public section

/-! Character orthogonality bounds the order of the scalar kernel. -/
noncomputable section
open Finset
open scoped ComplexConjugate

namespace TotalProduct.Irrep

variable {G : Type*} [Group G] [Fintype G] (Y : Irrep G)

private theorem char_inv_conj (g : G) : Y.χ g⁻¹ = conj (Y.χ g) := by
  obtain ⟨b, hb⟩ := Y.exists_frame
  have h (x : G) : Y.χ x = ∑ i, Y.overlap (b i) x := by
    change LinearMap.trace ℂ Y.V (Y.ρ x) = _
    rw [LinearMap.trace_eq_matrix_trace ℂ b]
    apply sum_congr rfl
    intro i _
    simp [LinearMap.toMatrix_apply, overlap, cov, hb, Y.aver_basis_repr b hb]
  simp only [h, map_sum, overlap_inv]

private theorem char_square_sum : (∑ g : G, ‖Y.χ g‖ ^ 2) = (Fintype.card G : ℝ) := by
  have h := TensorTest.ip_orth Y Y
  simp only [TensorTest.ip, ite_true, Y.char_inv_conj, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum, Nat.card_eq_fintype_card] at h
  apply Complex.ofReal_injective
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simpa only [mul_one, Complex.ofReal_natCast] using (inv_mul_eq_iff_eq_mul₀ hn).mp h

theorem scalar_card_mul_degree_sq_le :
    Nat.card Y.scalarSubgroup * Y.d ^ 2 ≤ Fintype.card G := by
  classical
  let : Fintype Y.scalarSubgroup := Fintype.ofFinite _
  let e : Y.scalarSubgroup ↪ G := ⟨Subtype.val, Subtype.val_injective⟩
  let S := (univ : Finset Y.scalarSubgroup).map e
  obtain ⟨u, hu⟩ := exists_ne (0 : Y.V)
  have h (g : G) (hg : g ∈ S) : ‖Y.χ g‖ = Y.d := by
    obtain ⟨s, _, rfl⟩ := mem_map.mp hg
    obtain ⟨z, hz⟩ := (Y.mem_scalarSubgroup_iff (s : G)).mp s.property
    have ho : Y.overlap u (s : G) = z := by
      simp [overlap, hz, Y.cov_self u hu]
    have hn := Y.scalar_overlap u hu ⟨z, hz⟩
    rw [ho] at hn
    change ‖LinearMap.trace ℂ Y.V (Y.ρ (s : G))‖ = _
    rw [hz, map_smul, LinearMap.trace_one, smul_eq_mul, norm_mul, hn, one_mul]
    exact Complex.norm_natCast _
  have hsum := sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun g _ _ => sq_nonneg ‖Y.χ g‖)
  rw [Y.char_square_sum, sum_congr rfl (fun g hg => congrArg (fun t : ℝ => t^2) (h g hg)),
    sum_const, nsmul_eq_mul, card_map, card_univ, ← Nat.card_eq_fintype_card] at hsum
  exact_mod_cast hsum

theorem degree_sq_le_projective_card : Y.d ^ 2 ≤ Nat.card (G ⧸ Y.scalarSubgroup) := by
  have h := Y.scalar_card_mul_degree_sq_le
  rw [← Nat.card_eq_fintype_card, ← Y.scalarSubgroup.index_mul_card, mul_comm Y.scalarSubgroup.index] at h
  exact Nat.le_of_mul_le_mul_left h Nat.card_pos

theorem projective_card_three_small (hd : Y.d = 3)
    (hn : Fintype.card G = 12 ∨ Fintype.card G = 21 ∨ Fintype.card G = 24) :
    (Nat.card Y.scalarSubgroup = 1 ∧ Nat.card (G ⧸ Y.scalarSubgroup) = Fintype.card G) ∨
      (Fintype.card G = 24 ∧ Nat.card Y.scalarSubgroup = 2 ∧ Nat.card (G ⧸ Y.scalarSubgroup) = 12) := by
  have hs := Y.scalar_card_mul_degree_sq_le
  rw [hd] at hs
  have hdiv := Y.scalarSubgroup.card_subgroup_dvd_card
  rw [Nat.card_eq_fintype_card (α := G)] at hdiv
  have hp : 0 < Nat.card Y.scalarSubgroup := Nat.card_pos
  have hi := Y.scalarSubgroup.index_mul_card
  change Nat.card (G ⧸ Y.scalarSubgroup) * Nat.card Y.scalarSubgroup = Nat.card G at hi
  rw [Nat.card_eq_fintype_card (α := G)] at hi
  have he : Nat.card Y.scalarSubgroup = 1 ∨ Nat.card Y.scalarSubgroup = 2 := by omega
  rcases he with he | he
  · exact Or.inl ⟨he, by simpa only [he, mul_one] using hi⟩
  · rw [he] at hdiv hi
    exact Or.inr ⟨by omega, he, by omega⟩

end TotalProduct.Irrep

#print axioms TotalProduct.Irrep.scalar_card_mul_degree_sq_le
#print axioms TotalProduct.Irrep.degree_sq_le_projective_card
#print axioms TotalProduct.Irrep.projective_card_three_small
