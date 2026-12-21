module

public import Proof.WGProjectiveOrbitCount
public import Proof.WGProjectiveDegree
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.FieldTheory.Separable
public import Mathlib.Data.Set.Card

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Finite projective degree-two representations act on the complex projective line
with exactly two fixed points for every nonidentity projective element. -/
noncomputable section
open scoped LinearAlgebra.Projectivization
namespace TotalProduct.Irrep

open Projectivization Module.End MulAction
variable {G : Type*} [Group G] [Fintype G] (X : Irrep G)

private def linePerm : G →* Equiv.Perm (ℙ ℂ X.V) :=
  (MulAction.toPermHom (LinearMap.GeneralLinearGroup ℂ X.V) _).comp X.ρ.toHomUnits

omit [Fintype G] in
private theorem linePerm_smul_eq (g : G) (x y : ℙ ℂ X.V) :
    X.linePerm g x = y ↔ ∃ z : ℂ, X.ρ g x.rep = z • y.rep := by
  have hv : X.ρ g x.rep ≠ 0 := (smul_ne_zero_iff_ne (X.ρ.toHomUnits g)).mpr x.rep_nonzero
  have he : X.linePerm g x = Projectivization.mk ℂ (X.ρ g x.rep) hv := calc
    _ = X.linePerm g (Projectivization.mk ℂ x.rep x.rep_nonzero) :=
      congrArg (X.linePerm g) x.mk_rep.symm
    _ = _ := Projectivization.smul_mk (X.ρ.toHomUnits g) x.rep_nonzero
  have hie : (X.linePerm g x = y) ↔
      Projectivization.mk ℂ (X.ρ g x.rep) hv = Projectivization.mk ℂ y.rep y.rep_nonzero :=
    ⟨fun h => he.symm.trans (h.trans y.mk_rep.symm), fun h => he.trans (h.trans y.mk_rep)⟩
  rw [hie,mk_eq_mk_iff']
  exact ⟨fun ⟨z,hz⟩ => ⟨z,hz.symm⟩, fun ⟨z,hz⟩ => ⟨z,hz.symm⟩⟩

/-- The action of the scalar quotient on lines of the representation. -/
@[instance_reducible] def projectiveLineAction : MulAction (G ⧸ X.scalarSubgroup) (ℙ ℂ X.V) :=
  MulAction.compHom _ (QuotientGroup.lift _ X.linePerm fun g hg => by
    apply MonoidHom.mem_ker.mpr
    ext x
    obtain ⟨z,hz⟩ := (X.mem_scalarSubgroup_iff g).mp hg
    exact (linePerm_smul_eq X g x x).mpr ⟨z, by rw [hz, LinearMap.smul_apply, one_apply]⟩)

omit [Fintype G] in
theorem projective_smul_eq_iff (g : G) (x y : ℙ ℂ X.V) :
    letI := X.projectiveLineAction
    QuotientGroup.mk' X.scalarSubgroup g • x = y ↔ ∃ z : ℂ, X.ρ g x.rep = z • y.rep :=
  linePerm_smul_eq X g x y

omit [Fintype G] in
theorem projective_fixes_iff (g : G) (x : ℙ ℂ X.V) :
    letI := X.projectiveLineAction
    QuotientGroup.mk' X.scalarSubgroup g • x = x ↔ ∃ z : ℂ, X.ρ g x.rep = z • x.rep :=
  projective_smul_eq_iff X g x x

private theorem rho_isSemisimple (g : G) : Module.End.IsSemisimple (X.ρ g) := by
  let n := Fintype.card G
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C (1 : ℂ) hn one_ne_zero).squarefree
  simp only [map_sub, map_pow, Polynomial.aeval_X, map_one]
  rw [← map_pow, show g^n = 1 from pow_card_eq_one, map_one, sub_self]

private theorem distinct_eigenvalues (g : G) (hg : g ∉ X.scalarSubgroup) :
    ∃ a b : ℂ, a ≠ b ∧ HasEigenvalue (X.ρ g) a ∧ HasEigenvalue (X.ρ g) b := by
  let R : Module.End ℂ X.V := X.ρ g
  obtain ⟨a,ha⟩ := R.exists_eigenvalue
  obtain ⟨b,hab,hb⟩ : ∃ b : ℂ, a ≠ b ∧ R.HasEigenvalue b := by
    by_contra h
    have hle : (⨆ b : ℂ, R.eigenspace b) ≤ R.eigenspace a := by
      apply iSup_le
      intro b
      by_cases he : a = b
      · rw [he]
      · have hb : R.eigenspace b = ⊥ := by
          by_contra hb
          exact h ⟨b,he,hasEigenvalue_iff.mpr hb⟩
        rw [hb]
        exact bot_le
    rw [(rho_isSemisimple X g).iSup_eigenspace_eq_top] at hle
    have he := top_unique hle
    apply hg
    refine (X.mem_scalarSubgroup_iff g).mpr ⟨a,?_⟩
    ext v
    have hv : v ∈ R.eigenspace a := by rw [he]; exact Submodule.mem_top
    exact mem_eigenspace_iff.mp hv
  exact ⟨a,b,hab,ha,hb⟩

omit [Fintype G] in
private theorem same_eigenline (hd : X.d = 2) (g : G) (hg : g ∉ X.scalarSubgroup)
    (x y : ℙ ℂ X.V) (z : ℂ) (hx : X.ρ g x.rep = z • x.rep) (hy : X.ρ g y.rep = z • y.rep) :
    x = y := by
  by_contra hne
  have hli : LinearIndependent ℂ ![x.rep,y.rep] := linearIndependent_pair_iff_ne.mpr hne
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simpa only [Fintype.card_fin, Irrep.d] using hd.symm)
  apply hg
  refine (X.mem_scalarSubgroup_iff g).mpr ⟨z,?_⟩
  apply B.ext
  intro i
  change X.ρ g (B i) = z • B i
  rw [show B i = ![x.rep,y.rep] i by simp [B]]
  fin_cases i
  · exact hx
  · exact hy

omit [Fintype G] in
private theorem no_third_eigenvalue (hd : X.d = 2) (g : G) {a b z : ℂ}
    (hab : a ≠ b) (ha : HasEigenvalue (X.ρ g) a) (hb : HasEigenvalue (X.ρ g) b)
    (hz : HasEigenvalue (X.ρ g) z) : z = a ∨ z = b := by
  by_contra! hh
  obtain ⟨x,hx⟩ := ha.exists_hasEigenvector
  obtain ⟨y,hy⟩ := hb.exists_hasEigenvector
  obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
  let eigen : Fin 3 → ℂ := ![a,b,z]
  let vec : Fin 3 → X.V := ![x,y,v]
  have hinj : Function.Injective eigen := by
    intro i j he
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (hab he).elim
      | exact (hab he.symm).elim
      | exact (hh.1 he).elim
      | exact (hh.1 he.symm).elim
      | exact (hh.2 he).elim
      | exact (hh.2 he.symm).elim
  have hli := Module.End.eigenvectors_linearIndependent' (X.ρ g) eigen hinj vec (fun i => by
    fin_cases i
    · exact hx
    · exact hy
    · exact hv)
  have hc := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, show Module.finrank ℂ X.V = 2 from hd] at hc
  omega

omit [Fintype G] in
private theorem rep_of_eigen (g : G) {v : X.V} {z : ℂ} (hv : v ≠ 0) (he : X.ρ g v = z • v) :
    X.ρ g (Projectivization.mk ℂ v hv).rep = z • (Projectivization.mk ℂ v hv).rep := by
  obtain ⟨c,hc⟩ := Projectivization.exists_smul_eq_mk_rep (K := ℂ) v hv
  change (c : ℂ) • v = _ at hc
  rw [← hc, map_smul, he, smul_comm]

theorem projective_fixed_points_two (hd : X.d = 2) (p : G ⧸ X.scalarSubgroup) (hp : p ≠ 1) :
    letI := X.projectiveLineAction
    Nat.card (fixedBy (ℙ ℂ X.V) p) = 2 := by
  let : MulAction (G ⧸ X.scalarSubgroup) (ℙ ℂ X.V) := X.projectiveLineAction
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective X.scalarSubgroup p
  have hg : g ∉ X.scalarSubgroup := fun h => hp ((QuotientGroup.eq_one_iff _).mpr h)
  obtain ⟨a,b,hab,ha,hb⟩ := distinct_eigenvalues X g hg
  obtain ⟨v,hv⟩ := ha.exists_hasEigenvector
  obtain ⟨w,hw⟩ := hb.exists_hasEigenvector
  let A := Projectivization.mk ℂ v hv.2
  let B := Projectivization.mk ℂ w hw.2
  have hA : X.ρ g A.rep = a • A.rep := rep_of_eigen X g hv.2 (mem_eigenspace_iff.mp hv.1)
  have hB : X.ρ g B.rep = b • B.rep := rep_of_eigen X g hw.2 (mem_eigenspace_iff.mp hw.1)
  have hne : A ≠ B := by
    intro he
    rw [he] at hA
    exact hab (smul_left_injective ℂ B.rep_nonzero (hA.symm.trans hB))
  have he : fixedBy (ℙ ℂ X.V) (QuotientGroup.mk' X.scalarSubgroup g) = {A,B} := by
    ext x
    change (QuotientGroup.mk' X.scalarSubgroup g • x = x) ↔ x = A ∨ x = B
    rw [projective_fixes_iff X g x]
    constructor
    · rintro ⟨z,hz⟩
      have he' : HasEigenvalue (X.ρ g) z := by
        apply hasEigenvalue_iff.mpr
        intro h
        have hh := mem_eigenspace_iff.mpr hz
        rw [h] at hh
        exact x.rep_nonzero hh
      rcases no_third_eigenvalue X hd g hab ha hb he' with rfl | rfl
      · exact Or.inl (same_eigenline X hd g hg x A z hz hA)
      · exact Or.inr (same_eigenline X hd g hg x B z hz hB)
    · rintro (rfl | rfl)
      · exact ⟨a,hA⟩
      · exact ⟨b,hB⟩
  rw [he,Nat.card_coe_set_eq,Set.ncard_pair hne]

theorem projective_order_or_short_orbit (hd : X.d = 2) :
    letI := X.projectiveLineAction
    (∃ x : ℙ ℂ X.V, Nat.card (orbit (G ⧸ X.scalarSubgroup) x) ≤ 2) ∨
      ((Nat.card (G ⧸ X.scalarSubgroup) = 12 ∨ Nat.card (G ⧸ X.scalarSubgroup) = 24 ∨
        Nat.card (G ⧸ X.scalarSubgroup) = 60) ∧
        ∃ x : ℙ ℂ X.V, Nat.card (orbit (G ⧸ X.scalarSubgroup) x) = Nat.card (G ⧸ X.scalarSubgroup) / 3) := by
  let : MulAction (G ⧸ X.scalarSubgroup) (ℙ ℂ X.V) := X.projectiveLineAction
  let : Fintype (G ⧸ X.scalarSubgroup) := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card (α := G ⧸ X.scalarSubgroup)]
  apply ProjectiveOrbits.order_or_short_orbit (projective_fixed_points_two X hd)
  have h := X.degree_sq_le_projective_card
  simpa only [hd, Nat.card_eq_fintype_card, show 2^2 = (4:ℕ) by decide] using h

end TotalProduct.Irrep

#print axioms TotalProduct.Irrep.projective_fixed_points_two
#print axioms TotalProduct.Irrep.projective_order_or_short_orbit

