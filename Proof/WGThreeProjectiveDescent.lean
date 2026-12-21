module

public import Proof.WGProjectiveDegree
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! A determinant twist descends a degree-three representation with two scalar letters. -/
noncomputable section

namespace TotalProduct.Irrep

variable {G : Type*} [Group G] (Y : Irrep G)

private def twisted : Representation ℂ G Y.V where
  toFun g := LinearMap.det (Y.ρ g) • Y.ρ g
  map_one' := by simp
  map_mul' x y := by rw [map_mul, map_mul, smul_mul_smul_comm]

theorem three_descends_of_scalar_card_two (hd : Y.d = 3)
    (hn : Nat.card Y.scalarSubgroup = 2) :
    ∃ X : Irrep (G ⧸ Y.scalarSubgroup), X.d = 3 ∧
      ∀ g ∈ commutator G, X.χ (QuotientGroup.mk' Y.scalarSubgroup g) = Y.χ g := by
  let H := Y.scalarSubgroup
  let p := QuotientGroup.mk' H
  let D := (LinearMap.det : Module.End ℂ Y.V →* ℂ).comp Y.ρ
  have hz (g : G) : D g ≠ 0 := by
    intro h
    have he := D.map_mul g g⁻¹
    rw [mul_inv_cancel, map_one, h, zero_mul] at he
    exact one_ne_zero he
  have hker : H ≤ Y.twisted.ker := by
    intro g hg
    have hpow : (⟨g, hg⟩ : H) ^ 2 = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (hn ▸ orderOf_dvd_natCard (⟨g, hg⟩ : H))
    obtain ⟨z, hzg⟩ := (Y.mem_scalarSubgroup_iff g).mp hg
    have he : g ^ 2 = 1 := congrArg Subtype.val hpow
    have hp : (Y.ρ g) ^ 2 = 1 := by rw [← map_pow, he, map_one]
    have hm : (z ^ 2) • (1 : Module.End ℂ Y.V) = 1 := by
      simpa only [hzg, smul_pow, one_pow] using hp
    obtain ⟨v, hv⟩ := exists_ne (0 : Y.V)
    have hzs : z ^ 2 = 1 := by
      apply smul_left_injective ℂ hv
      simpa using congrArg (fun T : Module.End ℂ Y.V => T v) hm
    have h4 : z ^ 3 * z = 1 := by
      rw [← pow_succ, show 3+1 = 2+2 by decide, pow_add, hzs, one_mul]
    change LinearMap.det (Y.ρ g) • Y.ρ g = 1
    rw [hzg, LinearMap.det_smul, map_one, mul_one, smul_smul, show Module.finrank ℂ Y.V = 3 from hd, h4, one_smul]
  let σ : Representation ℂ (G ⧸ H) Y.V := QuotientGroup.lift H Y.twisted hker
  have hσ (g : G) : σ (p g) = D g • Y.ρ g := rfl
  have : Nontrivial (Subrepresentation σ) :=
    nontrivial_of_ne ⊥ ⊤ fun h =>
      (bot_ne_top : (⊥ : Submodule ℂ Y.V) ≠ ⊤) (congrArg Subrepresentation.toSubmodule h)
  have hI : Representation.IsIrreducible σ := by
    refine { eq_bot_or_eq_top := ?_ }
    intro S
    let T : Subrepresentation Y.ρ :=
      ⟨S.toSubmodule, fun g v hv => by
        have hw : σ (p g) v ∈ S.toSubmodule := S.apply_mem_toSubmodule (p g) hv
        rw [hσ, LinearMap.smul_apply] at hw
        exact (S.toSubmodule.smul_mem_iff (hz g)).mp hw⟩
    rcases eq_bot_or_eq_top T with h | h
    · left
      exact Subrepresentation.toSubmodule_injective (congrArg (fun T : Subrepresentation Y.ρ => T.toSubmodule) h)
    · right
      exact Subrepresentation.toSubmodule_injective (congrArg (fun T : Subrepresentation Y.ρ => T.toSubmodule) h)
  let X : Irrep (G ⧸ H) := { V := Y.V, ρ := σ, irr := hI }
  refine ⟨X, hd, fun g hg => ?_⟩
  have hl : D.toHomUnits g = 1 := Abelianization.commutator_subset_ker D.toHomUnits hg
  have hD : D g = 1 := congrArg Units.val hl
  change LinearMap.trace ℂ Y.V (σ (p g)) = Y.χ g
  rw [hσ, hD, one_smul]
  rfl

end TotalProduct.Irrep

#print axioms TotalProduct.Irrep.three_descends_of_scalar_card_two
