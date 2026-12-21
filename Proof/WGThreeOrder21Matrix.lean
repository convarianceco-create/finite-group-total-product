module

public import Proof.WGThreeOrder21Structure
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public section

/-! The three cyclic patterns of a degree-three representation at order 21. -/
noncomputable section

namespace TotalProduct.Irrep
variable {G : Type*} [Group G] [Fintype G] (Y : Irrep G)

private theorem apply_pow_of_eigen {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : Module.End ℂ V) (u : V) (z : ℂ) (hu : A u = z • u) (n : ℕ) :
    (A^n) u = z^n • u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hu, smul_smul, pow_succ]

set_option maxHeartbeats 900000 in
theorem three_order21_matrix (hd : Y.d = 3) (hn : Fintype.card G = 21) :
    ∃ (B : Module.Basis (Fin 3) ℂ Y.V) (L : Fin 7 × Fin 3 ≃ G) (z : ℂ), IsPrimitiveRoot z 7 ∧
      ∀ (m : Fin 7) (s i j : Fin 3),
        LinearMap.toMatrix B B (Y.ρ (L (m,s))) i j =
          if j+s = i then z^(m.val * 2^i.val) else 0 := by
  classical
  obtain ⟨a,b,ha,hb,hrel,hL⟩ := Y.three_order21_letters hd hn
  let L : Fin 7 × Fin 3 ≃ G := Equiv.ofBijective _ hL
  let A : Module.End ℂ Y.V := Y.ρ a
  let P : Module.End ℂ Y.V := Y.ρ b
  have hab : a*b = b*a^2 := by
    simpa only [← mul_assoc, mul_inv_cancel, one_mul] using congrArg (fun t => b*t) hrel
  have hAP : A*P = P*A^2 := by simpa only [map_mul,map_pow] using congrArg Y.ρ hab
  have hAp (v : Y.V) : A (P v) = P ((A^2) v) := DFunLike.congr_fun hAP v
  have hA₇ : A^7 = 1 := by
    change (Y.ρ a)^7 = _
    rw [← map_pow, ← ha, pow_orderOf_eq_one, map_one]
  have hP₃ : P^3 = 1 := by
    change (Y.ρ b)^3 = _
    rw [← map_pow, ← hb, pow_orderOf_eq_one, map_one]
  obtain ⟨z,hz⟩ := A.exists_eigenvalue
  obtain ⟨u,hu⟩ := hz.exists_hasEigenvector
  have hAu : A u = z • u := Module.End.mem_eigenspace_iff.mp hu.1
  have hz₇ : z^7 = 1 := by
    have h := apply_pow_of_eigen A u z hAu 7
    rw [hA₇, Module.End.one_apply] at h
    apply smul_left_injective ℂ hu.2
    change (z^7) • u = (1 : ℂ) • u
    simpa only [one_smul] using h.symm
  have hz₁ : z ≠ 1 := by
    intro he
    let E := A.eigenspace (1 : ℂ)
    have hm (v : Y.V) : v ∈ E ↔ A v = v := by
      rw [show E = A.eigenspace (1 : ℂ) from rfl, Module.End.mem_eigenspace_iff, one_smul]
    have hE : ∀ (g : G) (v : Y.V), v ∈ E → Y.ρ g v ∈ E := by
      intro g v hv
      obtain ⟨⟨i,j⟩,rfl⟩ := hL.2 g
      have hP (w : Y.V) (hw : w ∈ E) : P w ∈ E := by
        apply (hm _).mpr
        rw [hAp, pow_two, Module.End.mul_apply, (hm _).mp hw, (hm _).mp hw]
      have hp (n : ℕ) : (P^n) v ∈ E := by
        induction n with
        | zero => simpa using hv
        | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact hP _ ih
      have ha' (w : Y.V) (hw : w ∈ E) (n : ℕ) : (A^n) w ∈ E := by
        rw [apply_pow_of_eigen A w 1 (by simpa using (hm _).mp hw), one_pow, one_smul]
        exact hw
      simp only [map_mul, map_pow, Module.End.mul_apply]
      exact ha' _ (hp j.val) i.val
    let S : Subrepresentation Y.ρ := ⟨E, hE⟩
    have hnonzero : S ≠ ⊥ := by
      intro h
      have hv : u ∈ S.toSubmodule := (hm _).mpr (by simpa [he] using hAu)
      rw [h] at hv
      exact hu.2 hv
    have htop := (eq_bot_or_eq_top S).resolve_left hnonzero
    have hall (v : Y.V) : v ∈ E := by
      change v ∈ S.toSubmodule
      rw [htop]
      exact Submodule.mem_top
    have hA : A = 1 := by ext v; exact (hm v).mp (hall v)
    have hsa := (Y.mem_scalarSubgroup_iff a).mpr ⟨1, by rw [one_smul]; exact hA⟩
    have hs : Nat.card Y.scalarSubgroup = 1 := by
      rcases Y.projective_card_three_small hd (Or.inr (Or.inl hn)) with h | h
      · exact h.1
      · omega
    rw [(Subgroup.eq_bot_iff_card _).mpr hs, Subgroup.mem_bot] at hsa
    rw [hsa, orderOf_one] at ha
    omega
  have hzprim : IsPrimitiveRoot z 7 := IsPrimitiveRoot.iff_orderOf.mpr
    (((Nat.dvd_prime (by decide : Nat.Prime 7)).mp (orderOf_dvd_iff_pow_eq_one.mpr hz₇)).resolve_left
      (fun he => hz₁ (orderOf_eq_one_iff.mp he)))
  let v (i : Fin 3) := (P^i.val) u
  let μ (i : Fin 3) := z^(2^i.val : ℕ)
  have he (i : Fin 3) : A (v i) = μ i • v i := by
    have h1 : A (P u) = z^2 • P u := by rw [hAp, apply_pow_of_eigen A u z hAu, map_smul]
    have h2 : A ((P^2) u) = z^4 • (P^2) u := by
      simp only [pow_two P, Module.End.mul_apply]
      rw [hAp, apply_pow_of_eigen A (P u) (z^2) h1, map_smul, ← pow_mul]
    fin_cases i
    · simpa [v, μ] using hAu
    · exact h1
    · exact h2
  have hv (i : Fin 3) : v i ≠ 0 := by
    intro h
    change (Y.ρ b ^ i.val) u = 0 at h
    rw [← map_pow] at h
    have h' := congrArg (Y.ρ (b^i.val)⁻¹) h
    rw [map_zero, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h'
    exact hu.2 h'
  have hμ : Function.Injective μ := by
    intro i j h
    change z^(2^i.val : ℕ) = z^(2^j.val : ℕ) at h
    have hlt : ∀ k : Fin 3, (2^k.val : ℕ) < 7 := by decide
    exact (show ∀ i j : Fin 3, (2^i.val : ℕ) = 2^j.val → i=j by decide) i j
      (hzprim.pow_inj (hlt i) (hlt j) h)
  have hli := A.eigenvectors_linearIndependent' μ hμ v
    (fun i => ⟨Module.End.mem_eigenspace_iff.mpr (he i), hv i⟩)
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simpa [Irrep.d] using hd.symm)
  have hB (i : Fin 3) : B i = v i := by simp [B]
  have hstep (j : Fin 3) : P (v j) = v (j+1) := by
    fin_cases j
    · change P ((P^0) u) = (P^1) u
      simp
    · change P ((P^1) u) = (P^2) u
      rw [← Module.End.mul_apply, ← pow_succ']
    · change P ((P^2) u) = (P^0) u
      rw [← Module.End.mul_apply, ← pow_succ', hP₃, pow_zero]
  have hp (s j : Fin 3) : (P^s.val) (v j) = v (j+s) := by
    fin_cases s
    · change (P^0) (v j) = v (j+0)
      simp
    · change (P^1) (v j) = v (j+1)
      rw [pow_one, hstep]
    · change (P^2) (v j) = v (j+2)
      rw [pow_two, Module.End.mul_apply, hstep, hstep, add_assoc]
      rfl
  refine ⟨B,L,z,hzprim,fun m s i j => ?_⟩
  have ha' : (A^m.val) (v (j+s)) = z^(m.val * 2^(j+s).val) • v (j+s) := by
    rw [apply_pow_of_eigen A _ (μ _) (he _) m.val, show μ (j+s) = _ from rfl, ← pow_mul,
      Nat.mul_comm (2^(j+s).val) m.val]
  have hL' : L (m,s) = a^m.val * b^s.val := rfl
  rw [hL', LinearMap.toMatrix_apply, map_mul, map_pow, map_pow, Module.End.mul_apply, hB]
  change B.repr ((A^m.val) ((P^s.val) (v j))) i = _
  rw [hp, ha', ← hB, map_smul, Finsupp.smul_apply, B.repr_self, Finsupp.single_apply]
  split_ifs with hij
  · simp [smul_eq_mul, hij]
  · simp [smul_eq_mul]

end TotalProduct.Irrep

#print axioms TotalProduct.Irrep.three_order21_matrix
