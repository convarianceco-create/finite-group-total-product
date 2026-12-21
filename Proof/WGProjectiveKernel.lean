module

public import Proof.WGOverlap
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

@[expose] public section

/-! Scalar kernel and projective fibers of a complex irreducible representation. -/

noncomputable section

namespace TotalProduct.Irrep

variable {G : Type*} [Group G] (Y : Irrep G)

/-- The subgroup of elements acting as a scalar. -/
def scalarSubgroup : Subgroup G :=
  (Subgroup.center (Module.End ℂ Y.V)ˣ).comap Y.ρ.toHomUnits

instance : Y.scalarSubgroup.Normal := by
  unfold scalarSubgroup
  infer_instance

theorem scalar_of_commutes {A : Module.End ℂ Y.V}
    (h : ∀ g, Commute A (Y.ρ g)) :
    ∃ z : ℂ, A = z • (1 : Module.End ℂ Y.V) := by
  let T : Y.ρ.IntertwiningMap Y.ρ := ⟨A, fun g => (h g).eq⟩
  obtain ⟨z,hz⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := Y.ρ)).2 T
  exact ⟨z, (congrArg Representation.IntertwiningMap.toLinearMap hz).symm⟩

theorem mem_scalarSubgroup_iff (g : G) :
    g ∈ Y.scalarSubgroup ↔ ∃ z : ℂ, Y.ρ g = z • (1 : Module.End ℂ Y.V) := by
  change Y.ρ.toHomUnits g ∈ Subgroup.center (Module.End ℂ Y.V)ˣ ↔ _
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    apply Y.scalar_of_commutes
    intro k
    exact (congrArg Units.val (h (Y.ρ.toHomUnits k))).symm
  · rintro ⟨z,hz⟩ u
    apply Units.ext
    change (u : Module.End ℂ Y.V) * Y.ρ g = Y.ρ g * u
    rw [hz, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

theorem projective_eq_iff_smul (g h : G) :
    QuotientGroup.mk' Y.scalarSubgroup g = QuotientGroup.mk' Y.scalarSubgroup h ↔
      ∃ z : ℂ, Y.ρ g = z • Y.ρ h := by
  rw [← div_eq_one, ← map_div]
  change ((g/h : G) : G ⧸ Y.scalarSubgroup) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff, Y.mem_scalarSubgroup_iff]
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z, ?_⟩
    have he := congrArg (fun a => a * Y.ρ h) hz
    rwa [← map_mul, show (g/h)*h = g by simp [div_eq_mul_inv, mul_assoc],
      smul_mul_assoc, one_mul] at he
  · rintro ⟨z,hz⟩
    refine ⟨z, ?_⟩
    rw [div_eq_mul_inv, map_mul, hz, smul_mul_assoc, ← map_mul, mul_inv_cancel, map_one]

variable [Fintype G]

theorem projective_eq_iff_unit_smul (g h : G) :
    QuotientGroup.mk' Y.scalarSubgroup g = QuotientGroup.mk' Y.scalarSubgroup h ↔
      ∃ z : ℂ, ‖z‖ = 1 ∧ Y.ρ g = z • Y.ρ h := by
  refine ⟨fun he => ?_, fun ⟨z,_,hz⟩ => (Y.projective_eq_iff_smul g h).mpr ⟨z,hz⟩⟩
  obtain ⟨z,hz⟩ := (Y.projective_eq_iff_smul g h).mp he
  have hs : Y.ρ (g*h⁻¹) = z • (1 : Module.End ℂ Y.V) := by
    rw [map_mul, hz, smul_mul_assoc, ← map_mul, mul_inv_cancel, map_one]
  obtain ⟨u,hu⟩ := exists_ne (0 : Y.V)
  have ho : Y.overlap u (g*h⁻¹) = z := by simp [overlap, hs, Y.cov_self u hu]
  exact ⟨z, ho ▸ Y.scalar_overlap u hu ⟨z,hs⟩, hz⟩

omit [Fintype G] in
theorem projective_subsingleton_of_cyclic [IsCyclic (G ⧸ Y.scalarSubgroup)] :
    Subsingleton (G ⧸ Y.scalarSubgroup) := by
  let p := QuotientGroup.mk' Y.scalarSubgroup
  obtain ⟨x,hx⟩ := exists_zpow_surjective (G ⧸ Y.scalarSubgroup)
  obtain ⟨g,hg⟩ := (QuotientGroup.mk'_surjective Y.scalarSubgroup) x
  have hc (k : G) : Commute (Y.ρ g) (Y.ρ k) := by
    obtain ⟨n,hn⟩ := hx (p k)
    have hq : p k = p (g^n) := by
      rw [map_zpow, hg]
      exact hn.symm
    obtain ⟨z,hz⟩ := (Y.projective_eq_iff_smul k (g^n)).mp hq
    change Y.ρ g * Y.ρ k = Y.ρ k * Y.ρ g
    rw [hz, mul_smul_comm, smul_mul_assoc, ((Commute.refl g).zpow_right n).map Y.ρ |>.eq]
  have hm : g ∈ Y.scalarSubgroup := (Y.mem_scalarSubgroup_iff g).mpr (Y.scalar_of_commutes hc)
  have hg' : x = 1 := hg.symm.trans ((QuotientGroup.eq_one_iff g).mpr hm)
  have h1 (y : G ⧸ Y.scalarSubgroup) : y = 1 := by
    obtain ⟨n,hn⟩ := hx y
    change x^n = y at hn
    rw [hg', one_zpow] at hn
    exact hn.symm
  exact ⟨fun a b => (h1 a).trans (h1 b).symm⟩

theorem projective_sq_eq_one_of_card_four (hn : Nat.card (G ⧸ Y.scalarSubgroup) = 4)
    (p : G ⧸ Y.scalarSubgroup) : p^2 = 1 := by
  have hdiv : orderOf p ∣ 4 := hn ▸ orderOf_dvd_natCard p
  have h4 : orderOf p ≠ 4 := by
    intro he
    let := isCyclic_of_orderOf_eq_card p (he.trans hn.symm)
    let := Y.projective_subsingleton_of_cyclic
    have h := Nat.card_unique (α := G ⧸ Y.scalarSubgroup)
    omega
  have hle : orderOf p ≤ 4 := Nat.le_of_dvd (by decide) hdiv
  have hd : orderOf p ∣ 2 :=
    (show ∀ n : Fin 5, n.val ∣ 4 → n.val ≠ 4 → n.val ∣ 2 by decide)
      ⟨orderOf p, by omega⟩ hdiv h4
  exact orderOf_dvd_iff_pow_eq_one.mp hd

open scoped commutatorElement in
theorem commutator_le_scalar_of_projective_card_four
    (hn : Nat.card (G ⧸ Y.scalarSubgroup) = 4) : commutator G ≤ Y.scalarSubgroup := by
  rw [commutator_def]
  apply Subgroup.commutator_le.mpr
  intro g _ h _
  apply (QuotientGroup.eq_one_iff _).mp
  let p := QuotientGroup.mk' Y.scalarSubgroup
  change p ⁅g,h⁆ = 1
  rw [map_commutatorElement]
  apply commutatorElement_eq_one_iff_mul_comm.mpr
  have hi (a : G ⧸ Y.scalarSubgroup) : a⁻¹ = a :=
    (eq_inv_of_mul_eq_one_right (by simpa only [pow_two] using Y.projective_sq_eq_one_of_card_four hn a)).symm
  calc
    p g * p h = (p g * p h)⁻¹ := (hi _).symm
    _ = p h * p g := by rw [mul_inv_rev, hi, hi]

end TotalProduct.Irrep

#print axioms TotalProduct.Irrep.mem_scalarSubgroup_iff
#print axioms TotalProduct.Irrep.projective_eq_iff_unit_smul
#print axioms TotalProduct.Irrep.projective_sq_eq_one_of_card_four
