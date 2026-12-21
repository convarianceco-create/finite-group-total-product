module

public import Proof.WGThreePolynomial
public import Proof.WGScalarBias
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Put the direction at the first basis vector without changing the trace
or second principal-minor polynomial in Appendix C. -/

noncomputable section
open Finset MvPolynomial
open scoped ComplexConjugate

namespace TotalProduct.Irrep

open Fock.Three

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (X : Irrep G)

omit [DecidableEq G] in
set_option linter.style.haveILetI false in
theorem exists_three_frame_at (hd : X.d = 3) (u : X.V) (hu : X.aver u u = 1) :
    ∃ b : Module.Basis (Fin 3) ℂ X.V, b 0 = u ∧
      ∀ i j, X.aver (b i) (b j) = if i = j then 1 else 0 := by
  letI : NormedAddCommGroup X.V := X.innerCore.toNormedAddCommGroup
  letI : InnerProductSpace ℂ X.V := InnerProductSpace.ofCore X.innerCore.toCore
  let s : Set (Fin 3) := {0}
  have h : Orthonormal ℂ (s.domRestrict (fun _ => u)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have e : i = j := Subtype.ext ((Set.mem_singleton_iff.mp i.2).trans (Set.mem_singleton_iff.mp j.2).symm)
    rw [ite_eq_left e]
    change X.aver u u = 1
    exact hu
  obtain ⟨b, hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq (by simpa [d] using hd)
  exact ⟨b.toBasis, hb 0 (Set.mem_singleton 0), orthonormal_iff_ite.mp b.orthonormal⟩

omit [DecidableEq G] in
theorem aver_eq_basis_coord (b : Module.Basis (Fin 3) ℂ X.V)
    (hb : ∀ i j, X.aver (b i) (b j) = if i = j then 1 else 0) (i : Fin 3) (u : X.V) :
    X.aver (b i) u = b.repr u i := by
  conv_lhs => rw [← b.sum_repr u]
  simp only [map_sum, map_smul, hb, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ,
    ite_true]

omit [DecidableEq G] in
theorem pencil_eq_groupPencil (b : Module.Basis (Fin 3) ℂ X.V)
    (hb : ∀ i j, X.aver (b i) (b j) = if i = j then 1 else 0) :
    pencil (X.entry b) = groupPencil X.ρ b := by
  ext i j : 1
  simp [pencil, groupPencil, Polar.pencil, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    mul_comm, entry, X.aver_eq_basis_coord b hb, LinearMap.toMatrix_apply]

omit [DecidableEq G] in
theorem trace_pencil_pow_eq (b c : Module.Basis (Fin 3) ℂ X.V) (k : ℕ) :
    (groupPencil X.ρ b ^ k).trace = (groupPencil X.ρ c ^ k).trace := by
  let B := LinearMap.toMatrixAlgEquiv b
  let C := LinearMap.toMatrixAlgEquiv c
  change (Polar.pencil (fun g => B (X.ρ g)) ^ k).trace =
    (Polar.pencil (fun g => C (X.ρ g)) ^ k).trace
  simp only [Polar.pencil, Polar.words, Matrix.trace_sum]
  apply sum_congr rfl
  intro w _
  rw [Polar.trace_word (fun g => B (X.ρ g)) w, Polar.trace_word (fun g => C (X.ρ g)) w]
  congr 1
  have h (d : Module.Basis (Fin 3) ℂ X.V) :
      (List.ofFn fun i => LinearMap.toMatrixAlgEquiv d (X.ρ (w i))).prod =
        LinearMap.toMatrixAlgEquiv d (List.ofFn fun i => X.ρ (w i)).prod := by
    rw [map_list_prod, List.map_ofFn]
    rfl
  rw [h b, h c]
  exact (LinearMap.trace_eq_matrix_trace ℂ b _).symm.trans (LinearMap.trace_eq_matrix_trace ℂ c _)

omit [DecidableEq G] in
theorem sec_pencil_eq (b c : Module.Basis (Fin 3) ℂ X.V) :
    Polar.Three.sec (groupPencil X.ρ b) = Polar.Three.sec (groupPencil X.ρ c) := by
  have h₁ := X.trace_pencil_pow_eq b c 1
  have h₂ := X.trace_pencil_pow_eq b c 2
  rw [pow_one, pow_one] at h₁
  rw [Polar.Three.trace_sq, Polar.Three.trace_sq, h₁] at h₂
  exact mul_left_cancel₀ (show (2 : MvPolynomial G ℂ) ≠ 0 by norm_num) (sub_right_inj.mp h₂)

def directional (u : X.V) : MvPolynomial G ℂ := ∑ g, C (X.overlap u g) * MvPolynomial.X g

omit [DecidableEq G] in
theorem directional_at (b : Fin 3 → X.V)
    (hb : ∀ i j, X.aver (b i) (b j) = if i = j then 1 else 0) :
    X.directional (b 0) = pencil (X.entry b) 0 0 := by
  rw [directional, X.overlap_eq_entry b hb 0]
  rfl

/-- The same polynomial estimate at every unit direction, in a single fixed basis. -/
theorem three_directional_bound (hd : X.d = 3)
    (F : Finset G) (hf : ∀ g ∈ F, ∃ z : ℂ, X.ρ g = z • (1 : Module.End ℂ X.V))
    (hm : 2 ≤ Fᶜ.card) (b : Module.Basis (Fin 3) ℂ X.V)
    (u : X.V) (hu : X.aver u u = 1) :
    let m := Fᶜ.card
    let c₁ : ℝ := (2 / 3) * (m : ℝ) / (m + 2 : ℝ)
    let c₂ : ℝ := (1 / 3) * (m : ℝ) * (m - 1 : ℝ) / ((m + 2 : ℝ) * (m + 1 : ℝ))
    let B := groupPencil X.ρ b
    let a := X.directional u
    let P := a ^ 2 - C (c₁ : ℂ) * a * B.trace + C (c₂ : ℂ) * Polar.Three.sec B
    m.descFactorial 2 * (‖(P * a ^ (m - 2)).coeff (Fock.idx Fᶜ)‖ / (m.factorial : ℝ)) ^ 2 ≤
      ((Fintype.card G : ℝ) / 3)^2 * weight c₁ c₂ *
        (((Fintype.card G : ℝ) / 3 - F.card) / m) ^ (m - 2) := by
  obtain ⟨c, hcu, hc⟩ := X.exists_three_frame_at hd u hu
  have hdir := X.directional_at c hc
  rw [hcu] at hdir
  have ht := X.trace_pencil_pow_eq c b 1
  simp only [pow_one] at ht
  have hs := X.sec_pencil_eq c b
  have h := X.three_minor_coefficient_bound hd F hf hm c hc
  dsimp only at h ⊢
  rw [← hdir, X.pencil_eq_groupPencil c hc, ht, hs] at h
  exact h

end TotalProduct.Irrep

#print axioms TotalProduct.Irrep.three_directional_bound
