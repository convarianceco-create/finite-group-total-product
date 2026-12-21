module

public import Proof.WGProjectiveIcosahedral
public import Mathlib.Tactic.Module

@[expose] public section

/-! Trace conditions for determinant-one lifts of a projective generating pair. -/
noncomputable section

namespace TP144.Qu.Icosahedral
open TotalProduct Matrix

abbrev ComplexMatrix := Matrix (Fin 2) (Fin 2) ℂ

private theorem scalar_coefficient_zero {A : ComplexMatrix}
    (hA : ∀ z : ℂ, A ≠ z • (1 : ComplexMatrix)) {u v : ℂ}
    (h : u • A = v • (1 : ComplexMatrix)) : u = 0 := by
  by_contra hu
  apply hA (u⁻¹*v)
  rw [← smul_smul,← h,inv_smul_smul₀ hu]

private theorem homogeneousTrace_zero_of_pow_scalar {A : ComplexMatrix}
    (hA : ∀ z : ℂ, A ≠ z • (1 : ComplexMatrix)) (n : ℕ) {z : ℂ}
    (h : A^(n+1) = z • (1 : ComplexMatrix)) : Polar.H2 A n = 0 := by
  rw [Polar.matrix_pow_succ,smul_sub,smul_smul,← add_sub_assoc,
    add_comm (Polar.H2 A (n+1) • (1 : ComplexMatrix)),add_sub_assoc,← sub_smul] at h
  have h' := eq_sub_of_add_eq h
  rw [← sub_smul] at h'
  exact scalar_coefficient_zero hA h'

theorem trace_zero_of_square_scalar {A : ComplexMatrix}
    (hA : ∀ z : ℂ, A ≠ z • (1 : ComplexMatrix)) {z : ℂ}
    (h : A^2 = z • (1 : ComplexMatrix)) : A.trace = 0 := by
  simpa only [Polar.H2_one] using homogeneousTrace_zero_of_pow_scalar hA 1 h

private theorem trace_two {A : ComplexMatrix} (hdet : A.det = 1) :
    Polar.H2 A 2 = A.trace^2 - 1 := by
  have h := Polar.H2_step A 0
  simpa [hdet,pow_two,Polar.H2_zero,Polar.H2_one] using h

theorem trace_sq_of_cube_scalar {A : ComplexMatrix} (hdet : A.det = 1)
    (hA : ∀ z : ℂ, A ≠ z • (1 : ComplexMatrix)) {z : ℂ}
    (h : A^3 = z • (1 : ComplexMatrix)) : A.trace^2 = 1 := by
  exact sub_eq_zero.mp ((trace_two hdet).symm.trans (homogeneousTrace_zero_of_pow_scalar hA 2 h))

theorem trace_poly_of_fifth_scalar {A : ComplexMatrix} (hdet : A.det = 1)
    (hA : ∀ z : ℂ, A ≠ z • (1 : ComplexMatrix)) {z : ℂ}
    (h : A^5 = z • (1 : ComplexMatrix)) : A.trace^4 - 3*A.trace^2 + 1 = 0 := by
  have h3 : Polar.H2 A 3 = A.trace^3 - 2*A.trace := by
    have hh := Polar.H2_step A 1
    simp only [Nat.reduceAdd, trace_two hdet, Polar.H2_one,hdet,one_mul] at hh
    rw [hh]; ring
  have h4 : Polar.H2 A 4 = A.trace^4 - 3*A.trace^2 + 1 := by
    have hh := Polar.H2_step A 2
    simp only [Nat.reduceAdd,h3,trace_two hdet,hdet,one_mul] at hh
    rw [hh]; ring
  exact h4.symm.trans (homogeneousTrace_zero_of_pow_scalar hA 4 h)

def highTrace : ℂ := (1 + (Real.sqrt 5 : ℂ))/2
def lowTrace : ℂ := ((Real.sqrt 5 : ℂ) - 1)/2

theorem trace_fifth_values (t : ℂ) (h : t^4-3*t^2+1=0) :
    t = highTrace ∨ t = -highTrace ∨ t = lowTrace ∨ t = -lowTrace := by
  let s : ℂ := (Real.sqrt 5 : ℂ)
  have hs : s^2 = 5 := by
    change ((Real.sqrt 5 : ℂ))^2 = 5
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hf : (t^2 - highTrace^2)*(t^2 - lowTrace^2) = 0 := by
    change (t^2 - ((1+s)/2)^2)*(t^2 - ((s-1)/2)^2) = 0
    linear_combination h + ((s^2+3)/16-t^2/2)*hs
  rcases mul_eq_zero.mp hf with hf | hf
  · exact (sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hf)).imp_right Or.inl
  · exact Or.inr (Or.inr (sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hf)))

variable {G : Type*} [Group G] [Fintype G]

theorem det_one_phase (Y : Irrep G) (B : Module.Basis (Fin 2) ℂ Y.V) (g : G) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ (u • LinearMap.toMatrix B B (Y.ρ g)).det = 1 := by
  let M := (LinearMap.toMatrixAlgEquiv B).toMonoidHom.comp Y.ρ
  let D := Matrix.detMonoidHom.comp M
  have h : (D g)^Fintype.card G = 1 := by rw [← map_pow,pow_card_eq_one,map_one]
  have hD : ‖D g‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h Fintype.card_ne_zero
  have hD₀ : D g ≠ 0 := fun h => by simp [h] at hD
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (D g)⁻¹ zero_lt_two
  have hU : ‖u‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg u) (by decide : (2:ℕ) ≠ 0)).mp
    rw [← norm_pow,hu,norm_inv,hD,inv_one]
  refine ⟨u,hU,?_⟩
  change (u • M g).det = 1
  rw [Matrix.det_smul,Fintype.card_fin,hu]
  exact inv_mul_cancel₀ hD₀

omit [Fintype G] in
theorem nonscalar_of_projective_ne_one (Y : Irrep G) (B : Module.Basis (Fin 2) ℂ Y.V)
    {g : G} (hg : QuotientGroup.mk' Y.scalarSubgroup g ≠ 1)
    {u : ℂ} (hu : u ≠ 0) (z : ℂ) :
    u • LinearMap.toMatrix B B (Y.ρ g) ≠ z • (1 : ComplexMatrix) := by
  intro h
  apply hg
  refine (QuotientGroup.eq_one_iff _).mpr ((Y.mem_scalarSubgroup_iff _).mpr ⟨u⁻¹*z,?_⟩)
  let F := LinearMap.toMatrixAlgEquiv B
  apply F.injective
  rw [map_smul,map_one]
  rw [← smul_smul,← h,inv_smul_smul₀ hu]
  rfl

omit [Fintype G] in
theorem scalar_power_of_projective_power (Y : Irrep G) (B : Module.Basis (Fin 2) ℂ Y.V)
    {g : G} (n : ℕ) (hg : QuotientGroup.mk' Y.scalarSubgroup g ^ n = 1) (u : ℂ) :
    ∃ z : ℂ, (u • LinearMap.toMatrix B B (Y.ρ g))^n = z • (1 : ComplexMatrix) := by
  rw [← map_pow] at hg
  obtain ⟨z,hz⟩ := (Y.mem_scalarSubgroup_iff _).mp ((QuotientGroup.eq_one_iff _).mp hg)
  let F := LinearMap.toMatrixAlgEquiv B
  refine ⟨u^n*z,?_⟩
  change (u • F (Y.ρ g))^n = _
  rw [smul_pow,← map_pow,← map_pow,hz,map_smul,map_one,smul_smul]

end TP144.Qu.Icosahedral

#print axioms TP144.Qu.Icosahedral.trace_poly_of_fifth_scalar
#print axioms TP144.Qu.Icosahedral.trace_fifth_values
#print axioms TP144.Qu.Icosahedral.det_one_phase
