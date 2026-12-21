module

public import Proof.WGThreeLoad
public import Mathlib.GroupTheory.PGroup

@[expose] public section

/-! Three central letters suffice for the degree-three bound at order 27. -/

noncomputable section
open Finset

namespace TotalProduct.Irrep

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (X : Irrep G)

omit [Fintype G] [DecidableEq G] in
theorem scalar_of_center {g : G} (hg : g ∈ Subgroup.center G) :
    ∃ z : ℂ, X.ρ g = z • (1 : Module.End ℂ X.V) := by
  let T : X.ρ.IntertwiningMap X.ρ :=
    { toLinearMap := X.ρ g
      isIntertwining' := fun x => by
        change X.ρ g * X.ρ x = X.ρ x * X.ρ g
        rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hg x] }
  obtain ⟨z, hz⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := X.ρ)).2 T
  exact ⟨z, (congrArg Representation.IntertwiningMap.toLinearMap hz).symm⟩

theorem three_load27 (hd : X.d = 3) (hn : Fintype.card G = 27) : load X < 1301/1000 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hn' : Nat.card G = 3^3 := by rw [Nat.card_eq_fintype_card, hn]; decide
  obtain ⟨k, hk, hcard⟩ := IsPGroup.card_center_eq_prime_pow hn' (by decide : 0 < 3)
  have hcenter : 3 ≤ (univ : Finset (Subgroup.center G)).card := by
    rw [card_univ, ← Nat.card_eq_fintype_card, hcard]
    exact (show 3^1 = 3 from rfl) ▸ Nat.pow_le_pow_right (by decide : 0 < 3) hk
  obtain ⟨Z, _, hZ⟩ := exists_subset_card_eq hcenter
  let e : Subgroup.center G ↪ G := ⟨Subtype.val, Subtype.val_injective⟩
  let F := Z.map e
  have hc : F.card = 3 := (card_map e).trans hZ
  have hf : ∀ g ∈ F, ∃ z : ℂ, X.ρ g = z • (1 : Module.End ℂ X.V) := by
    intro g hg
    obtain ⟨w, _, rfl⟩ := mem_map.mp hg
    exact X.scalar_of_center w.2
  have h := X.three_load_pow_le hd F hf (by rw [card_compl, hc, hn]; decide)
  rw [hn, hc] at h
  have hX : 0 ≤ load X := mul_nonneg (scale_pos _).le (norm_nonneg _)
  apply (pow_lt_pow_iff_left₀ hX (by norm_num : (0 : ℝ) ≤ 1301/1000) (by decide : (8 : ℕ) ≠ 0)).mp
  refine h.trans_lt ?_
  norm_num [threeBiasSquare, Fock.Three.weight, threeMinorC1, threeMinorC2, Nat.cast_choose_two, Nat.descFactorial_succ]

end TotalProduct.Irrep

#print axioms TotalProduct.Irrep.three_load27
