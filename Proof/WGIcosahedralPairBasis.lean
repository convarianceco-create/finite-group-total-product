module

public import Proof.WGIcosahedralTrace
public import Proof.WGKleinBasis

@[expose] public section

/-! A determinant-one pair with traces \(0,1,t\) is determined up to change of basis
provided \(t^2\ne3\). -/
noncomputable section
namespace TP144.Qu.Icosahedral
open Matrix TotalProduct

private theorem quadratic_pair (A B : ComplexMatrix) :
    A*B+B*A = B.trace • A + A.trace • B + ((A*B).trace - A.trace*B.trace) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

private theorem adjusted_pair (A B : ComplexMatrix) {t : ℂ}
    (ha : A.trace = 0) (hb : B.trace = 1) (hab : (A*B).trace = t)
    (hda : A.det = 1) (hdb : B.det = 1) :
    let J := B - (1/2 : ℂ) • 1 + (t/2) • A
    A*A = -1 ∧ J*J = ((t^2-3)/4) • 1 ∧ A*J = -(J*A) := by
  dsimp only
  let J := B - (1/2 : ℂ) • 1 + (t/2) • A
  have haa : A*A = -1 := by simpa [ha,hda,pow_two] using Polar.matrix_sq A
  have hbb : B*B = B-1 := by simpa [hb,hdb,pow_two] using Polar.matrix_sq B
  have he : A*B+B*A = A + t • 1 := by simpa [ha,hb,hab] using quadratic_pair A B
  refine ⟨haa, ?_, eq_neg_of_add_eq_zero_left ?_⟩
  · change J*J = _
    calc
      _ = B*B - B + (t/2) • (A*B+B*A) - (t/2) • A +
          (t/2)^2 • (A*A) + (1/4 : ℂ) • 1 := by
        unfold J
        simp only [add_mul,mul_add,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,
          mul_one,one_mul]
        module
      _ = _ := by rw [haa,hbb,he]; module
  · change A*J+J*A = 0
    calc
      _ = (A*B+B*A)-A+t • (A*A) := by
        unfold J
        simp only [mul_add,add_mul,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
        module
      _ = 0 := by rw [he,haa]; module

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private theorem canonical_pair_basis (D : Module.Basis (Fin 2) ℂ V)
    (A B : Module.End ℂ V) {t u : ℂ} (hu : u^2*((t^2-3)/4) = -1)
    (ha : (LinearMap.toMatrix D D A).trace = 0)
    (hb : (LinearMap.toMatrix D D B).trace = 1)
    (hab : (LinearMap.toMatrix D D A * LinearMap.toMatrix D D B).trace = t)
    (hda : (LinearMap.toMatrix D D A).det = 1)
    (hdb : (LinearMap.toMatrix D D B).det = 1) :
    ∃ C : Module.Basis (Fin 2) ℂ V,
      LinearMap.toMatrix C C A = Klein.representative 1 ∧
      LinearMap.toMatrix C C B =
        (1/2 : ℂ) • 1 - (t/2) • Klein.representative 1 + u⁻¹ • Klein.representative 2 := by
  let F := LinearMap.toMatrixAlgEquiv D
  let J := B - (1/2 : ℂ) • 1 + (t/2) • A
  have hFJ : F J = F B - (1/2 : ℂ) • 1 + (t/2) • F A := by
    simp only [J,map_add,map_sub,map_smul,map_one]
  obtain ⟨hh₁,hh₂,hh₃⟩ := adjusted_pair _ _ ha hb hab hda hdb
  have hA : A*A = -1 := by
    apply F.injective
    rw [map_mul,map_neg,map_one]
    exact hh₁
  have hJ : J*J = ((t^2-3)/4) • (1 : Module.End ℂ V) := by
    apply F.injective
    simp only [map_mul,map_smul,map_one,hFJ]
    exact hh₂
  have hAJ : A*J = -(J*A) := by
    apply F.injective
    simp only [map_mul,map_neg,hFJ]
    exact hh₃
  have hu₀ : u ≠ 0 := by intro h; simp [h] at hu
  have hU : (u • J)*(u • J) = -(1 : Module.End ℂ V) := by
    rw [smul_mul_smul_comm,← pow_two,hJ,smul_smul,hu,neg_one_smul]
  have hAU : A*(u • J) = -((u • J)*A) := by
    rw [mul_smul_comm,smul_mul_assoc,hAJ,smul_neg]
  have hd : Module.finrank ℂ V = 2 := by rw [Module.finrank_eq_card_basis D,Fintype.card_fin]
  obtain ⟨C,hC,hCJ,_⟩ := Klein.quaternion_basis hd A (u • J) hA hU hAU
  have hJC : LinearMap.toMatrix C C J = u⁻¹ • Klein.representative 2 := by
    rw [map_smul] at hCJ
    rw [← hCJ,inv_smul_smul₀ hu₀]
  refine ⟨C,hC,?_⟩
  have hB : B = (1/2 : ℂ) • 1 - (t/2) • A + J := by unfold J; abel
  rw [hB,map_add,map_sub,map_smul,map_smul,hC,hJC,LinearMap.toMatrix_one]

theorem realize_pair_in_basis (D : Module.Basis (Fin 2) ℂ V)
    (A B : Module.End ℂ V) (a b : ComplexMatrix) {t : ℂ} (ht : t^2 ≠ 3)
    (ha : (LinearMap.toMatrix D D A).trace = 0) (ha' : a.trace = 0)
    (hb : (LinearMap.toMatrix D D B).trace = 1) (hb' : b.trace = 1)
    (hab : (LinearMap.toMatrix D D A * LinearMap.toMatrix D D B).trace = t) (hab' : (a*b).trace = t)
    (hda : (LinearMap.toMatrix D D A).det = 1) (hda' : a.det = 1)
    (hdb : (LinearMap.toMatrix D D B).det = 1) (hdb' : b.det = 1) :
    ∃ E : Module.Basis (Fin 2) ℂ V,
      LinearMap.toMatrix E E A = a ∧ LinearMap.toMatrix E E B = b := by
  let F := LinearMap.toMatrixAlgEquiv D
  let A' := F.symm a
  let B' := F.symm b
  have hA' : LinearMap.toMatrix D D A' = a := F.apply_symm_apply a
  have hB' : LinearMap.toMatrix D D B' = b := F.apply_symm_apply b
  have hc : (t^2-3)/4 ≠ 0 := div_ne_zero (sub_ne_zero.mpr ht) (by norm_num)
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq ((-1 : ℂ)/((t^2-3)/4)) zero_lt_two
  have hU : u^2 * ((t^2-3)/4) = -1 := by rw [hu,div_mul_cancel₀ _ hc]
  obtain ⟨C,hC₁,hC₂⟩ := canonical_pair_basis D A B hU ha hb hab hda hdb
  obtain ⟨C',hC₁',hC₂'⟩ := canonical_pair_basis D A' B' hU
    (by rw [hA']; exact ha') (by rw [hB']; exact hb')
    (by rw [hA',hB']; exact hab') (by rw [hA']; exact hda') (by rw [hB']; exact hdb')
  let e := C'.equiv C (Equiv.refl (Fin 2))
  have transport {M M' : Module.End ℂ V}
      (h : LinearMap.toMatrix C C M = LinearMap.toMatrix C' C' M') :
      LinearMap.toMatrix (D.map e) (D.map e) M = LinearMap.toMatrix D D M' := by
    have he : LinearMap.toMatrix C' C e.toLinearMap = 1 := LinearMap.toMatrix_basis_equiv C C'
    have hM : M ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ M' := by
      apply (LinearMap.toMatrix C' C).injective
      rw [LinearMap.toMatrix_comp C' C C,LinearMap.toMatrix_comp C' C' C,he,mul_one,one_mul,h]
    rw [LinearMap.toMatrix_map_left,LinearMap.toMatrix_map_right,hM]
    simp [← LinearMap.comp_assoc]
  exact ⟨D.map e,(transport (hC₁.trans hC₁'.symm)).trans hA',
    (transport (hC₂.trans hC₂'.symm)).trans hB'⟩

end TP144.Qu.Icosahedral

#print axioms TP144.Qu.Icosahedral.realize_pair_in_basis
