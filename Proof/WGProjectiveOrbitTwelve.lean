module

public import Proof.WGProjectiveLines
public import Proof.WGThreeSymmetricCharacter
public import Mathlib.GroupTheory.IndexNormal

@[expose] public section

/-! An order-twelve projective group with a four-point orbit is alternating. -/
noncomputable section
open scoped LinearAlgebra.Projectivization
namespace TotalProduct.Irrep

open MulAction
variable {G : Type*} [Group G] [Fintype G] (X : Irrep G)

theorem alternating_of_projective_twelve (hd : X.d = 2)
    (hn : Nat.card (G ⧸ X.scalarSubgroup) = 12)
    (hshort : letI := X.projectiveLineAction
      ∀ x : ℙ ℂ X.V, 2 < Nat.card (orbit (G ⧸ X.scalarSubgroup) x)) :
    Nonempty ((G ⧸ X.scalarSubgroup) ≃* alternatingGroup (Fin 4)) := by
  classical
  let K := G ⧸ X.scalarSubgroup
  let : MulAction K (ℙ ℂ X.V) := X.projectiveLineAction
  rcases X.projective_order_or_short_orbit hd with ⟨x,hx⟩ | ⟨_,x,hx⟩
  · exact False.elim ((not_le_of_gt (hshort x)) hx)
  have hx' : Nat.card (orbit K x) = 4 := hx.trans (by rw [hn])
  let P : SubMulAction K (ℙ ℂ X.V) :=
    ⟨orbit K x, fun g {y} ⟨k,hk⟩ => ⟨g*k, by
      change (g*k) • x = g • y
      change k • x = y at hk
      rw [mul_smul,hk]⟩⟩
  have hP : Nat.card P = 4 := hx'
  let : Finite P := Nat.finite_of_card_ne_zero (by rw [hP]; decide)
  let : Fintype P := Fintype.ofFinite _
  let e : P ≃ Fin 4 := Fintype.equivFinOfCardEq (by simpa only [Nat.card_eq_fintype_card] using hP)
  let φ := MulAction.toPermHom K P
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro k hk
    by_contra hk'
    have hf (y : P) : k • (y : ℙ ℂ X.V) = y := by
      exact congrArg Subtype.val (DFunLike.congr_fun hk y)
    let f : P → fixedBy (ℙ ℂ X.V) k := fun y => ⟨y.val,hf y⟩
    have hi : Function.Injective f :=
      fun _ _ h => Subtype.ext (congrArg (fun y : fixedBy (ℙ ℂ X.V) k => y.val) h)
    let : Finite (fixedBy (ℙ ℂ X.V) k) :=
      Nat.finite_of_card_ne_zero (by rw [X.projective_fixed_points_two hd k hk']; decide)
    have hc := Nat.card_le_card_of_injective f hi
    rw [hP, X.projective_fixed_points_two hd k hk'] at hc
    omega
  let ψ := e.permCongrHom.toMonoidHom.comp φ
  have hψ : Function.Injective ψ := e.permCongrHom.injective.comp hφ
  let H := ψ.range
  let U : K ≃* H := MulEquiv.ofBijective ψ.rangeRestrict
    ⟨fun _ _ h => hψ (congrArg Subtype.val h),ψ.rangeRestrict_surjective⟩
  have hcard : Nat.card H = 12 := (Nat.card_congr U.toEquiv).symm.trans hn
  have hindex : H.index = 2 := by
    have hc := H.index_mul_card
    have hs : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
      rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
      decide
    rw [hcard,hs] at hc
    omega
  let : H.Normal := H.normal_of_index_eq_two hindex
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsCyclic ((Equiv.Perm (Fin 4)) ⧸ H) := isCyclic_of_prime_card hindex
  let : IsMulCommutative ((Equiv.Perm (Fin 4)) ⧸ H) := IsCyclic.isMulCommutative
  have hle : alternatingGroup (Fin 4) ≤ H := by
    rw [← TP144.Rot.Symmetric.commutator_perm_four, ← QuotientGroup.ker_mk' H]
    exact Abelianization.commutator_subset_ker (QuotientGroup.mk' H)
  have ha : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup,Nat.card_eq_fintype_card,Fintype.card_fin]
    decide
  have heq := Subgroup.eq_of_le_of_card_ge hle (by rw [hcard,ha])
  exact ⟨U.trans (MulEquiv.subgroupCongr heq.symm)⟩

end TotalProduct.Irrep

#print axioms TotalProduct.Irrep.alternating_of_projective_twelve

