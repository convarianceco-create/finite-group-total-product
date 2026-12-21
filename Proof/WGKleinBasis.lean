module

public import Proof.WGKleinBias
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Module

@[expose] public section

/-! An anticommuting pair of square-minus-one operators has the quaternion frame. -/

noncomputable section
open Complex

namespace TotalProduct.Klein

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem quaternion_basis (hd : Module.finrank ℂ V = 2) (A B : Module.End ℂ V)
    (ha : A*A = -1) (hb : B*B = -1) (hab : A*B = -(B*A)) :
    ∃ b : Module.Basis (Fin 2) ℂ V,
      LinearMap.toMatrix b b A = representative 1 ∧
      LinearMap.toMatrix b b B = representative 2 ∧
      LinearMap.toMatrix b b (A*B) = representative 3 := by
  have hAp (v : V) : A (A v) = -v := by
    simpa only [Module.End.mul_apply, LinearMap.neg_apply, Module.End.one_apply] using
      DFunLike.congr_fun ha v
  have hBp (v : V) : B (B v) = -v := by
    simpa only [Module.End.mul_apply, LinearMap.neg_apply, Module.End.one_apply] using
      DFunLike.congr_fun hb v
  have hAB (v : V) : A (B v) = -B (A v) := by
    simpa only [Module.End.mul_apply, LinearMap.neg_apply] using DFunLike.congr_fun hab v
  have : Nontrivial V := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℂ V)
  obtain ⟨u,hu⟩ : ∃ u : V, A u + I • u ≠ 0 := by
    by_contra! h
    have hA (v : V) : A v = (-I) • v := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left (h v)
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    have hB : B v ≠ 0 := by
      intro h0
      have h1 := hBp v
      rw [h0,map_zero] at h1
      exact hv (neg_eq_zero.mp h1.symm)
    have he := hAB v
    rw [hA v, hA (B v), map_smul, ← neg_smul] at he
    have hinj := smul_left_injective ℂ hB he
    exact I_ne_zero (by linear_combination -hinj/2)
  let x := A u + I • u
  let y := -B x
  have hx : x ≠ 0 := hu
  have hy : y ≠ 0 := by
    intro he
    have hz : B x = 0 := neg_eq_zero.mp he
    have hh := hBp x
    rw [hz, map_zero] at hh
    exact hx (neg_eq_zero.mp hh.symm)
  have hAx : A x = I • x := by
    dsimp only [x]
    rw [map_add, map_smul, hAp, smul_add, smul_smul, ← pow_two, I_sq, neg_one_smul]
    abel
  have hAy : A y = (-I) • y := by
    dsimp [y]
    rw [map_neg, hAB, hAx, map_smul, neg_neg, smul_neg, neg_smul, neg_neg]
  have hBx : B x = -y := by simp [y]
  have hBy : B y = x := by simp [y, hBp]
  let μ : Fin 2 → ℂ := ![I,-I]
  let v : Fin 2 → V := ![x,y]
  have hμ : Function.Injective μ := by
    intro i j he
    fin_cases i <;> fin_cases j
    · rfl
    · have h : I = -I := he
      exact (I_ne_zero (by linear_combination h/2)).elim
    · have h : -I = I := he
      exact (I_ne_zero (by linear_combination -h/2)).elim
    · rfl
  have hli : LinearIndependent ℂ v := by
    apply A.eigenvectors_linearIndependent' μ hμ
    intro i
    fin_cases i
    · exact ⟨Module.End.mem_eigenspace_iff.mpr hAx,hx⟩
    · exact ⟨Module.End.mem_eigenspace_iff.mpr hAy,hy⟩
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simpa using hd.symm)
  have hb₀ : b 0 = x := by simp [b,v]
  have hb₁ : b 1 = y := by simp [b,v]
  have hA₀ : A (b 0) = I • b 0 := by rw [hb₀, hAx]
  have hA₁ : A (b 1) = (-I) • b 1 := by rw [hb₁, hAy]
  have hB₀ : B (b 0) = -b 1 := by rw [hb₀, hb₁, hBx]
  have hB₁ : B (b 1) = b 0 := by rw [hb₀, hb₁, hBy]
  have ha' : LinearMap.toMatrix b b A = representative 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, hA₀, hA₁,
        representative, TP144.spin]
  have hb' : LinearMap.toMatrix b b B = representative 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, hB₀, hB₁,
        representative, TP144.spin]
  have hab' : representative 1 * representative 2 = representative 3 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [representative, TP144.spin, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨b, ha', hb', by rw [LinearMap.toMatrix_mul, ha', hb', hab']⟩

end TotalProduct.Klein

#print axioms TotalProduct.Klein.quaternion_basis
