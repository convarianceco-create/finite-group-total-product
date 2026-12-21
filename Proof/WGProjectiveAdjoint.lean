module

public import Proof.WGProjectiveKernel
public import Proof.TensorExclusion
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour

@[expose] public section

/-! The two-dimensional adjoint character on small-order projective elements. -/
noncomputable section
namespace TotalProduct.TensorTest

variable {G : Type*} [Group G] (X : Irrep G)

private theorem scalar_of_smul_eq (a : G) {u v : ℂ} (hu : u ≠ 0)
    (h : u • X.ρ a = v • (1 : Module.End ℂ X.V)) :
    QuotientGroup.mk' X.scalarSubgroup a = 1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  refine (X.mem_scalarSubgroup_iff a).mpr ⟨u⁻¹ * v, ?_⟩
  rw [← smul_smul, ← h, inv_smul_smul₀ hu]

/-- The adjoint character is four on every scalar lift in degree two. -/
theorem adj_of_projective_one (hd : X.d = 2) (a : G)
    (ha : QuotientGroup.mk' X.scalarSubgroup a = 1) : adj X.χ a = 4 := by
  let E := Module.End ℂ X.V
  obtain ⟨u, hu⟩ := (X.mem_scalarSubgroup_iff a).mp ((QuotientGroup.eq_one_iff _).mp ha)
  have hai : QuotientGroup.mk' X.scalarSubgroup a⁻¹ = 1 := by rw [map_inv, ha, inv_one]
  obtain ⟨v, hv⟩ := (X.mem_scalarSubgroup_iff a⁻¹).mp ((QuotientGroup.eq_one_iff _).mp hai)
  have hp := X.ρ.map_mul a a⁻¹
  rw [mul_inv_cancel, map_one, hu, hv, smul_mul_smul_comm, one_mul] at hp
  have huv : u * v = 1 := smul_left_injective ℂ (one_ne_zero : (1 : E) ≠ 0)
    (hp.symm.trans (one_smul ℂ (1 : E)).symm)
  have htr (g : G) (z : ℂ) (hz : X.ρ g = z • (1 : E)) : X.χ g = z * 2 := by
    change LinearMap.trace ℂ X.V (X.ρ g) = _
    rw [hz, map_smul, LinearMap.trace_one, smul_eq_mul, show Module.finrank ℂ X.V = 2 from hd]
    rfl
  rw [adj, htr _ _ hu, htr _ _ hv]
  calc
    (u * 2) * (v * 2) = (u * v) * 4 := by ring
    _ = 4 := by rw [huv, one_mul]

private theorem quadratic_identity (hd : X.d = 2) (a : G)
    (δ : ℂ) (hδ : δ = (X.χ a ^ 2 - X.χ (a*a)) / 2) :
    X.ρ a * X.ρ a + δ • (1 : Module.End ℂ X.V) = X.χ a • X.ρ a := by
  have h := trace_formula X hd a a
  rw [← two_smul ℂ (X.ρ a * X.ρ a), ← two_smul ℂ (X.χ a • X.ρ a)] at h
  apply smul_right_injective (M := Module.End ℂ X.V) (by norm_num : (2 : ℂ) ≠ 0)
  change (2 : ℂ) • _ = (2 : ℂ) • _
  have hz : (X.χ (a*a) - X.χ a * X.χ a) + 2 * δ = 0 := by rw [hδ]; ring
  rw [smul_add, smul_smul, h, add_assoc, ← add_smul, hz, zero_smul, add_zero]

/-- A lift of a nonidentity projective involution has trace zero. -/
theorem trace_zero_of_projective_sq (hd : X.d = 2) (a : G)
    (hne : QuotientGroup.mk' X.scalarSubgroup a ≠ 1)
    (ha : QuotientGroup.mk' X.scalarSubgroup a ^ 2 = 1) : X.χ a = 0 := by
  let δ := (X.χ a ^ 2 - X.χ (a*a)) / 2
  have ha' : QuotientGroup.mk' X.scalarSubgroup (a*a) = 1 := by simpa [pow_two] using ha
  obtain ⟨u, hu⟩ := (X.mem_scalarSubgroup_iff _).mp ((QuotientGroup.eq_one_iff _).mp ha')
  rw [map_mul] at hu
  have h := quadratic_identity X hd a δ rfl
  rw [hu, ← add_smul] at h
  by_contra ht
  exact hne (scalar_of_smul_eq X a ht h.symm)

/-- At an element of projective order three, the adjoint character is one. -/
theorem adj_of_projective_cube (hd : X.d = 2) (a : G)
    (hne : QuotientGroup.mk' X.scalarSubgroup a ≠ 1)
    (ha : QuotientGroup.mk' X.scalarSubgroup a ^ 3 = 1) : adj X.χ a = 1 := by
  let E := Module.End ℂ X.V
  let A := X.ρ a
  let B := X.ρ a⁻¹
  let t := X.χ a
  let δ := (t ^ 2 - X.χ (a*a)) / 2
  have h : A*A + δ • (1 : E) = t • A := quadratic_identity X hd a δ rfl
  have hab : A*B = 1 := by dsimp [A,B]; rw [← map_mul, mul_inv_cancel, map_one]
  have hB : A + δ • B = t • (1 : E) := by
    simpa only [add_mul, mul_assoc, hab, mul_one, smul_mul_assoc, one_mul] using congrArg (· * B) h
  have hδ : δ ≠ 0 := by
    intro hz
    rw [hz, zero_smul, add_zero] at hB
    exact hne (scalar_of_smul_eq X a one_ne_zero (by simpa [A] using hB))
  have ha' : QuotientGroup.mk' X.scalarSubgroup ((a*a)*a) = 1 := by simpa [pow_succ] using ha
  obtain ⟨u, hu⟩ := (X.mem_scalarSubgroup_iff _).mp ((QuotientGroup.eq_one_iff _).mp ha')
  have hA : (A*A)*A = u • (1 : E) := by simpa [A, map_mul] using hu
  have hc : (u • (1 : E)) + δ • A = t • (A*A) := by
    simpa only [add_mul, smul_mul_assoc, one_mul, hA] using congrArg (· * A) h
  have hc' : (u • (1 : E)) + δ • A = (t*t) • A - (t*δ) • (1 : E) := by
    rw [hc, eq_sub_of_add_eq h, smul_sub, smul_smul, smul_smul]
  have hscalar : (t*t-δ) • A = (u+t*δ) • (1 : E) := by
    rw [sub_smul, add_smul]
    calc
      (t*t) • A - δ • A = ((t*t) • A - (t*δ) • (1 : E)) + (t*δ) • (1 : E) - δ • A := by abel
      _ = _ := by rw [← hc']; abel
  have heq : t*t = δ := by
    by_contra hne'
    exact hne (scalar_of_smul_eq X a (sub_ne_zero.mpr hne') hscalar)
  have htrace : t + δ * X.χ a⁻¹ = t * 2 := by
    have hl := congrArg (LinearMap.trace ℂ X.V) hB
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, LinearMap.trace_one,
      show Module.finrank ℂ X.V = 2 from hd, Nat.cast_ofNat] at hl
    exact hl
  have ht : δ * X.χ a⁻¹ = t := by linear_combination htrace
  change t * X.χ a⁻¹ = 1
  apply mul_left_cancel₀ hδ
  calc
    δ * (t * X.χ a⁻¹) = t * (δ * X.χ a⁻¹) := by ring
    _ = δ * 1 := by rw [ht, heq, mul_one]

end TotalProduct.TensorTest

#print axioms TotalProduct.TensorTest.adj_of_projective_one
#print axioms TotalProduct.TensorTest.trace_zero_of_projective_sq
#print axioms TotalProduct.TensorTest.adj_of_projective_cube

