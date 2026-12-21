module

public import Proof.WGMinorCoefficient
public import Proof.WGThreeDirections

@[expose] public section

/-! Change the first frame vector while keeping the principal-minor weights fixed. -/

noncomputable section
open Finset MvPolynomial
open scoped ComplexConjugate

namespace TotalProduct.DirectionMoments

variable {r : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]

theorem quadratic_entries (B : Matrix (Fin (r+1)) (Fin (r+1)) R) (u : Fin (r+1) → ℂ) :
    quadratic B u = ∑ i, ∑ j, (conj (u i) * u j) • B i j := by
  change (∑ i, conj (u i) • eval₂Hom (RingHom.id R) (fun j => algebraMap ℂ R (u j)) (row B i)) = _
  simp only [row, map_sum, map_mul, eval₂Hom_X', eval₂Hom_C, RingHom.id_apply, smul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Algebra.smul_def, map_mul]
  ring

end TotalProduct.DirectionMoments

namespace TotalProduct.Irrep

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (Y : Irrep G)

omit [DecidableEq G] in
set_option linter.style.haveILetI false in
theorem exists_frame_at {r : ℕ} (hd : Y.d = r+1) (u : Y.V) (hu : Y.aver u u = 1) :
    ∃ b : Module.Basis (Fin (r+1)) ℂ Y.V, b 0 = u ∧
      ∀ i j, Y.aver (b i) (b j) = if i = j then 1 else 0 := by
  letI : NormedAddCommGroup Y.V := Y.innerCore.toNormedAddCommGroup
  letI : InnerProductSpace ℂ Y.V := InnerProductSpace.ofCore Y.innerCore.toCore
  let s : Set (Fin (r+1)) := {0}
  have h : Orthonormal ℂ (s.domRestrict (fun _ => u)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have e : i = j := Subtype.ext ((Set.mem_singleton_iff.mp i.2).trans (Set.mem_singleton_iff.mp j.2).symm)
    rw [ite_eq_left e]
    exact hu
  obtain ⟨b, hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq (by simpa [d] using hd)
  exact ⟨b.toBasis, hb 0 (Set.mem_singleton 0), orthonormal_iff_ite.mp b.orthonormal⟩

omit [DecidableEq G] in
theorem aver_basis_repr {I : Type*} [DecidableEq I] [Fintype I] (b : Module.Basis I ℂ Y.V)
    (hb : ∀ i j, Y.aver (b i) (b j) = if i = j then 1 else 0) (i : I) (u : Y.V) :
    Y.aver (b i) u = b.repr u i := by
  conv_lhs => rw [← b.sum_repr u]
  simp only [map_sum, map_smul, hb, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]

omit [DecidableEq G] in
theorem groupPencil_entry {I : Type*} [DecidableEq I] [Fintype I] (b : Module.Basis I ℂ Y.V)
    (hb : ∀ i j, Y.aver (b i) (b j) = if i = j then 1 else 0) (ij : I × I) :
    groupPencil Y.ρ b ij.1 ij.2 = ∑ g, C (Y.entry b ij g) * X g := by
  simp [groupPencil, Polar.pencil, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    mul_comm, entry, Y.aver_basis_repr b hb, LinearMap.toMatrix_apply]

omit [DecidableEq G] in
theorem groupPencil_charpolyRev {I : Type*} [Fintype I] [DecidableEq I]
    (b c : Module.Basis I ℂ Y.V) : (groupPencil Y.ρ b).charpolyRev = (groupPencil Y.ρ c).charpolyRev := by
  let Cₘ := (C : ℂ →+* MvPolynomial G ℂ).mapMatrix (m := I)
  let U := Cₘ (b.toMatrix c)
  let V := Cₘ (c.toMatrix b)
  have hVU : V * U = 1 := by
    change Cₘ (c.toMatrix b) * Cₘ (b.toMatrix c) = 1
    rw [← map_mul, Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self, map_one]
  have he : groupPencil Y.ρ b = U * groupPencil Y.ρ c * V := by
    simp only [groupPencil, Polar.pencil, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine sum_congr rfl fun g _ => congrArg (fun A => (X g : MvPolynomial G ℂ) • A) ?_
    change Cₘ (LinearMap.toMatrix b b (Y.ρ g)) = U * Cₘ (LinearMap.toMatrix c c (Y.ρ g)) * V
    dsimp only [U, V]
    rw [← map_mul, ← map_mul, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, he, Matrix.charpoly_mul_comm _ V,
    ← Matrix.mul_assoc, hVU, Matrix.one_mul]

omit [DecidableEq G] in
theorem principalMinorSum_groupPencil {r : ℕ} (b c : Module.Basis (Fin (r+1)) ℂ Y.V) (j : ℕ) :
    DirectionMoments.principalMinorSum (groupPencil Y.ρ b) j =
      DirectionMoments.principalMinorSum (groupPencil Y.ρ c) j := by
  have h := congrArg (fun p : Polynomial (MvPolynomial G ℂ) => p.coeff j) (Y.groupPencil_charpolyRev b c)
  rw [DirectionMoments.charpolyRev_coeff, DirectionMoments.charpolyRev_coeff] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h

omit [DecidableEq G] in
theorem aver_frame_coords {I : Type*} [Fintype I] (b : Module.Basis I ℂ Y.V) (u : I → ℂ) (v : Y.V) :
    Y.aver (b.equivFun.symm u) v = ∑ i, conj (u i) * Y.aver (b i) v := by
  rw [← Y.aver_symm, b.equivFun_symm_apply u, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, map_mul, Y.aver_symm]

omit [DecidableEq G] in
theorem unit_frame_coords {I : Type*} [Fintype I] [DecidableEq I] (b : Module.Basis I ℂ Y.V)
    (hb : ∀ i j, Y.aver (b i) (b j) = if i = j then 1 else 0) (u : I → ℂ)
    (hu : (∑ i, ‖u i‖^2) = 1) : Y.aver (b.equivFun.symm u) (b.equivFun.symm u) = 1 := by
  rw [Y.aver_frame_coords]
  simp only [Y.aver_basis_repr b hb, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply,
    mul_comm (conj (_ : ℂ)), Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum,
    hu, Complex.ofReal_one]

omit [DecidableEq G] in
theorem directional_quad {r : ℕ} (b : Module.Basis (Fin (r+1)) ℂ Y.V)
    (hb : ∀ i j, Y.aver (b i) (b j) = if i = j then 1 else 0) (u : Fin (r+1) → ℂ)
    (hu : (∑ i, ‖u i‖^2) = 1) :
    Y.directional (b.equivFun.symm u) = DirectionMoments.quadratic (groupPencil Y.ρ b) u := by
  rw [DirectionMoments.quadratic_entries, directional]
  have hb' (i j : Fin (r+1)) : groupPencil Y.ρ b i j = ∑ g, C (Y.entry b (i,j) g) * X g :=
    Y.groupPencil_entry b hb (i,j)
  simp only [hb', smul_sum,
    sum_comm (s := (univ : Finset (Fin (r+1)))) (t := (univ : Finset G))]
  apply sum_congr rfl
  intro g _
  have he : Y.overlap (b.equivFun.symm u) g = ∑ i, ∑ j, (conj (u i) * u j) * Y.entry b (i,j) g := by
    simp only [overlap, cov, Y.unit_frame_coords b hb u hu, inv_one, one_smul, Y.aver_frame_coords]
    refine sum_congr rfl fun i _ => ?_
    rw [b.equivFun_symm_apply u, map_sum, map_sum, mul_sum]
    simp only [map_smul, smul_eq_mul, mul_assoc, entry]
  simp only [he, map_sum, sum_mul, map_mul, smul_eq_C_mul, mul_assoc]

end TotalProduct.Irrep

#print axioms TotalProduct.Irrep.principalMinorSum_groupPencil
#print axioms TotalProduct.Irrep.directional_quad
