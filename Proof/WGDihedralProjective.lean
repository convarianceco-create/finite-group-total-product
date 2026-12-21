module

public import Proof.WGProjectiveKernel
public import Proof.WGUniformPair
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public section

/-! Projective dihedral representations in degree two reduce to a uniform matrix alphabet. -/
noncomputable section
namespace TotalProduct.Dihedral
open DihedralGroup

variable {G : Type*} [Group G] [Fintype G]

/-- Standard lifts of the rotations and reflections of the dihedral group. -/
def letter {m : ℕ} (ζ : ℂ) : DihedralGroup m → Matrix (Fin 2) (Fin 2) ℂ
  | r j => !![1, 0; 0, ζ^j.val]
  | sr j => !![0, 1; ζ^(-j).val, 0]

private theorem eigen_pow {V : Type*} [AddCommGroup V] [Module ℂ V]
    (R : Module.End ℂ V) (v : V) (α : ℂ) (hv : R v = α • v) (n : ℕ) :
    (R^n) v = α^n • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv, smul_smul, pow_succ]

private theorem eigen_norm (X : Irrep G) (a : G) (v : X.V) (hv : v ≠ 0)
    (α : ℂ) (he : X.ρ a v = α • v) : ‖α‖ = 1 := by
  have h := eigen_pow (X.ρ a) v α he (Fintype.card G)
  rw [← map_pow, pow_card_eq_one, map_one, Module.End.one_apply] at h
  have hroot : α ^ Fintype.card G = 1 :=
    smul_left_injective ℂ hv (h.symm.trans (one_smul ℂ v).symm)
  exact Complex.norm_eq_one_of_pow_eq_one hroot Fintype.card_ne_zero

set_option maxHeartbeats 850000 in
theorem alphabet_of_projective_dihedral (X : Irrep G) (hd : X.d = 2) {m : ℕ} [NeZero m]
    (hm : 3 ≤ m) (e : (G ⧸ X.scalarSubgroup) ≃* DihedralGroup m) :
    ∃ (B : Module.Basis (Fin 2) ℂ X.V) (ζ : ℂ) (z : G → ℂ), IsPrimitiveRoot ζ m ∧
      (∀ g, ‖z g‖ = 1) ∧
      ∀ g, LinearMap.toMatrix B B (X.ρ g) =
        z g • letter ζ (e (QuotientGroup.mk' X.scalarSubgroup g)) := by
  classical
  let q := QuotientGroup.mk' X.scalarSubgroup
  let p := e.toMonoidHom.comp q
  have hp : Function.Surjective p := e.surjective.comp (QuotientGroup.mk'_surjective _)
  have heq (g h : G) : p g = p h ↔ q g = q h := e.injective.eq_iff
  have hker (g : G) : p g = 1 ↔ g ∈ X.scalarSubgroup := by
    rw [← p.map_one, heq, q.map_one]
    exact QuotientGroup.eq_one_iff _
  obtain ⟨a,ha⟩ := hp (r 1)
  obtain ⟨b,hb⟩ := hp (sr 0)
  let E := Module.End ℂ X.V
  let R : E := X.ρ a
  let Ri : E := X.ρ a⁻¹
  let S : E := X.ρ b
  have hRn : a ∉ X.scalarSubgroup := by
    rw [← hker, ha]
    intro h
    have ho : orderOf (r (1 : ZMod m)) = m := orderOf_r_one
    rw [h, orderOf_one] at ho
    omega
  have hsquare : b*b ∈ X.scalarSubgroup := by
    rw [← hker, map_mul, hb, sr_mul_self]
  obtain ⟨u,hu⟩ := (X.mem_scalarSubgroup_iff _).mp hsquare
  have hS : S*S = u • (1 : E) := by simpa only [map_mul] using hu
  obtain ⟨c,_,hc⟩ := (X.projective_eq_iff_unit_smul (a*b) (b*a⁻¹)).mp
    ((heq _ _).mp (by rw [map_mul, map_mul, map_inv, ha, hb, r_mul_sr, inv_r, sr_mul_r]; simp))
  have hRS : R*S = c • (S*Ri) := by simpa only [map_mul] using hc
  let lift : DihedralGroup m → G
    | r j => a^j.val
    | sr j => (a^(-j).val)*b
  have hLift (k : DihedralGroup m) : p (lift k) = k := by
    cases k with
    | r j => simp [lift, ha]
    | sr j =>
      change p (a^(-j).val*b) = sr j
      rw [map_mul, map_pow, ha, hb, r_one_pow, ZMod.natCast_zmod_val, r_mul_sr]
      simp
  have hletters (g : G) : ∃ d : ℂ, ‖d‖ = 1 ∧ X.ρ g = d • X.ρ (lift (p g)) :=
    (X.projective_eq_iff_unit_smul g (lift (p g))).mp ((heq _ _).mp (hLift _).symm)
  obtain ⟨α,hα⟩ := R.exists_eigenvalue
  obtain ⟨v,hv⟩ := hα.exists_hasEigenvector
  have hRv : R v = α • v := Module.End.mem_eigenspace_iff.mp hv.1
  have hαnorm : ‖α‖ = 1 := eigen_norm X a v hv.2 α hRv
  have hα₀ : α ≠ 0 := fun h => by simp [h] at hαnorm
  let μ := c * α⁻¹
  have hRi (x : X.V) (hx : R x = α • x) : Ri x = α⁻¹ • x := by
    have h := congrArg Ri hx
    change (Ri*R) x = _ at h
    rw [show Ri*R = 1 by dsimp [Ri,R]; rw [← map_mul, inv_mul_cancel, map_one],
      Module.End.one_apply, map_smul] at h
    calc
      Ri x = α⁻¹ • (α • Ri x) := (inv_smul_smul₀ hα₀ _).symm
      _ = α⁻¹ • x := congrArg (α⁻¹ • ·) h.symm
  have hRSw (x : X.V) (hx : R x = α • x) : R (S x) = μ • S x := by
    have h := DFunLike.congr_fun hRS x
    rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply, hRi x hx,
      map_smul, smul_smul] at h
    exact h
  have hμne : μ ≠ α := by
    intro he
    let L := R.eigenspace α
    have hmem (x : X.V) : x ∈ L ↔ R x = α • x := Module.End.mem_eigenspace_iff
    have hpres (g : G) (x : X.V) (hx : x ∈ L) : X.ρ g x ∈ L := by
      obtain ⟨d,_,h⟩ := hletters g
      rw [h, LinearMap.smul_apply]
      apply L.smul_mem
      have hpw (j : ℕ) (y : X.V) (hy : y ∈ L) : (R^j) y ∈ L := by
        rw [eigen_pow R y α ((hmem y).mp hy)]
        exact L.smul_mem _ hy
      cases p g with
      | r j => simpa only [lift, map_pow] using hpw j.val x hx
      | sr j =>
        simp only [lift, map_mul, map_pow, Module.End.mul_apply]
        exact hpw (-j).val (S x) ((hmem _).mpr ((hRSw x ((hmem x).mp hx)).trans (by rw [he])))
    let T : Subrepresentation X.ρ := ⟨L,hpres⟩
    have hT : T ≠ ⊥ := by
      intro h
      have h' : v ∈ T.toSubmodule := hv.1
      rw [h] at h'
      exact hv.2 h'
    have htop : L = ⊤ := congrArg Subrepresentation.toSubmodule ((eq_bot_or_eq_top T).resolve_left hT)
    apply hRn
    refine (X.mem_scalarSubgroup_iff a).mpr ⟨α, ?_⟩
    ext x
    change R x = α • x
    exact (hmem x).mp (htop.symm ▸ Submodule.mem_top)
  have hunorm : ‖u‖ = 1 := by
    have h := X.scalar_overlap v hv.2 ⟨u,hu⟩
    simpa [Irrep.overlap, hu, X.cov_self v hv.2] using h
  obtain ⟨η,hη⟩ := IsAlgClosed.exists_pow_nat_eq u zero_lt_two
  have hηnorm : ‖η‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg η) (by decide : (2 : ℕ) ≠ 0)).mp
    rw [← norm_pow, hη, hunorm]
  have hη₀ : η ≠ 0 := fun h => by simp [h] at hηnorm
  let w := η⁻¹ • S v
  have hRw : R w = μ • w := by
    dsimp [w]
    rw [map_smul, hRSw v hRv, smul_comm]
  have hSv : S v = η • w := by simp [w, smul_smul, hη₀]
  have hSw : S w = η • v := by
    dsimp [w]
    rw [map_smul, ← Module.End.mul_apply, hS, LinearMap.smul_apply,
      Module.End.one_apply, smul_smul, ← hη, pow_two, ← mul_assoc, inv_mul_cancel₀ hη₀, one_mul]
  have hw : w ≠ 0 := by
    intro h
    rw [h, map_zero] at hSw
    exact (smul_ne_zero hη₀ hv.2) hSw.symm
  let vec : Fin 2 → X.V := ![v,w]
  let roots : Fin 2 → ℂ := ![α,μ]
  have hvec (j : Fin 2) : R (vec j) = roots j • vec j := by
    fin_cases j
    · exact hRv
    · exact hRw
  have hvinj : Function.Injective roots := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hμne h.symm).elim
    · exact (hμne h).elim
    · rfl
  have hne (j : Fin 2) : vec j ≠ 0 := by
    fin_cases j
    · exact hv.2
    · exact hw
  have hli := R.eigenvectors_linearIndependent' roots hvinj vec
    (fun j => ⟨Module.End.mem_eigenspace_iff.mpr (hvec j), hne j⟩)
  let B := basisOfLinearIndependentOfCardEqFinrank hli
    (by simpa only [Fintype.card_fin, Irrep.d] using hd.symm)
  have hB (j : Fin 2) : B j = vec j := by simp [B]
  let M := LinearMap.toMatrixAlgEquiv B
  let ζ := μ / α
  have hdiag (k : ℕ) : M (X.ρ (a^k)) = α^k • (!![1,0;0,ζ^k] : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hμ : α^k * ζ^k = μ^k := by
      rw [← mul_pow, show α*ζ = μ by dsimp [ζ]; field_simp]
    ext i j
    rw [show M (X.ρ (a^k)) i j = B.repr ((X.ρ (a^k)) (B j)) i from LinearMap.toMatrix_apply _ _ _ _ _,
      map_pow, hB, eigen_pow R _ _ (hvec j), ← hB, map_smul, Finsupp.smul_apply, B.repr_self,
      Finsupp.single_apply]
    fin_cases i <;> fin_cases j <;> simp [roots, hμ, smul_eq_mul]
  have hsM : M S = η • (!![0,1;1,0] : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hs (j : Fin 2) : S (B j) = η • B (1-j) := by
      rw [hB, hB]
      fin_cases j
      · exact hSv
      · exact hSw
    ext i j
    rw [show M S i j = B.repr (S (B j)) i from LinearMap.toMatrix_apply _ _ _ _ _,
      hs, map_smul, Finsupp.smul_apply, B.repr_self, Finsupp.single_apply]
    fin_cases i <;> fin_cases j <;> simp [smul_eq_mul]
  have hpow (k : ℕ) : ζ^k = 1 ↔ p (a^k) = 1 := by
    rw [hker, X.mem_scalarSubgroup_iff]
    constructor
    · intro h
      refine ⟨α^k, M.injective ?_⟩
      rw [map_smul, map_one, hdiag, h]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    · rintro ⟨t,ht⟩
      have h := congrArg M ht
      rw [hdiag, map_smul, map_one] at h
      have h0 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) h
      have h1 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 1 1) h
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0 h1
      change α^k * 1 = t at h0
      rw [mul_one] at h0
      change α^k * ζ^k = t at h1
      exact mul_left_cancel₀ (pow_ne_zero k hα₀) (by simpa only [mul_one, h0] using h1)
  have hpow' (k : ℕ) : p (a^k) = 1 ↔ m ∣ k := by
    rw [map_pow, ha, ← orderOf_dvd_iff_pow_eq_one, orderOf_r_one]
  have hζ : IsPrimitiveRoot ζ m :=
    ⟨(hpow m).mpr ((hpow' m).mpr (dvd_refl _)), fun k hk => (hpow' k).mp ((hpow k).mp hk)⟩
  have hRep (k : DihedralGroup m) : ∃ d : ℂ, ‖d‖ = 1 ∧ M (X.ρ (lift k)) = d • letter ζ k := by
    cases k with
    | r j => exact ⟨α^j.val, by simp [norm_pow, hαnorm], hdiag _⟩
    | sr j =>
      refine ⟨α^(-j).val*η, by simp [norm_pow, hαnorm, hηnorm], ?_⟩
      change M (X.ρ (a^(-j).val*b)) = _
      rw [map_mul, map_mul, hdiag, hsM, smul_mul_smul_comm]
      congr 1
      ext i k
      fin_cases i <;> fin_cases k <;> simp [letter, Matrix.mul_apply, Fin.sum_univ_two]
  have hAll (g : G) : ∃ z : ℂ, ‖z‖ = 1 ∧ M (X.ρ g) = z • letter ζ (p g) := by
    obtain ⟨d,hd,he⟩ := hletters g
    obtain ⟨f,hf,hF⟩ := hRep (p g)
    exact ⟨d*f, by simp [hd,hf], by rw [he, map_smul, hF, smul_smul]⟩
  choose z hz hr using hAll
  exact ⟨B,ζ,z,hζ,hz,hr⟩

/-- Exact pairing for the actual ordering bias of a degree-two projective dihedral irreducible. -/
theorem norm_bias_eq_pair_of_projective_dihedral [DecidableEq G] (X : Irrep G) (hd : X.d = 2)
    {m : ℕ} [NeZero m] (hm : 3 ≤ m) (h : Nonempty ((G ⧸ X.scalarSubgroup) ≃* DihedralGroup m)) :
    ∃ (q : ℕ) (ζ : ℂ), 0 < q ∧ IsPrimitiveRoot ζ m ∧ Fintype.card G = 2*m*q ∧
      ‖X.bias‖ = ‖Polar.pair (Matrix.trace ((Polar.entryVars (Fin 2) ℂ)^(2*m*q)))
        (∏ k : DihedralGroup m, Polar.letterForm (letter ζ k)^q)‖ / (2 * ((2*m*q).factorial : ℝ)) := by
  classical
  obtain ⟨e⟩ := h
  obtain ⟨B,ζ,z,hζ,hz,hr⟩ := alphabet_of_projective_dihedral X hd hm e
  let p := e.toMonoidHom.comp (QuotientGroup.mk' X.scalarSubgroup)
  have hp : Function.Surjective p := e.surjective.comp (QuotientGroup.mk'_surjective _)
  let : Fintype p.ker := Fintype.ofFinite _
  let q := Fintype.card p.ker
  have hcard (k : DihedralGroup m) : Fintype.card {g : G // p g = k} = q :=
    Fintype.card_congr (MonoidHom.fiberEquivKerOfSurjective hp k)
  have hn : Fintype.card G = 2*m*q := by
    have hc := Subgroup.card_ker_mul_card_range p
    rw [p.range_eq_top_of_surjective hp, Subgroup.card_top, DihedralGroup.nat_card,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
    rw [← hc, mul_comm]
  have hpair := X.norm_bias_eq_pair_of_uniform B p (letter ζ) z hz hr q hcard
  rw [hd, Nat.cast_ofNat, hn] at hpair
  exact ⟨q, ζ, Fintype.card_pos, hζ, hn, hpair⟩

end TotalProduct.Dihedral

#print axioms TotalProduct.Dihedral.alphabet_of_projective_dihedral
#print axioms TotalProduct.Dihedral.norm_bias_eq_pair_of_projective_dihedral

