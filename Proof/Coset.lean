module

public import Proof.Transport
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
open scoped Classical
noncomputable section
namespace TotalProduct

variable {G K : Type*} [Group G] [Fintype G] [Group K] [Fintype K]

theorem abelian_prod_sq (A : Type*) [CommGroup A] [Fintype A] :
    (∏ a : A, a)^2 = 1 := by
  have he : (∏ a : A, a)⁻¹ = ∏ a : A, a := by
    rw [← Finset.prod_inv_distrib]
    exact Equiv.prod_comp (Equiv.inv A) id
  rw [sq]
  simpa only [he] using inv_mul_cancel (∏ a : A, a)

theorem ab_prod :
    (∏ g : G, Abelianization.of g) =
      (∏ a : Abelianization G, a) ^ Nat.card (commutator G) := by
  let π : G →* Abelianization G := Abelianization.of
  have hs : Function.Surjective π := QuotientGroup.mk_surjective
  rw [← Finset.prod_fiberwise Finset.univ π, ← Finset.prod_pow]
  refine Finset.prod_congr rfl ?_
  intro a _
  have hc : (Finset.univ.filter fun g : G => π g = a).card = Nat.card (commutator G) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Abelianization.ker_of]
    exact Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective hs a)
  calc
    _ = ∏ _g ∈ Finset.univ.filter (fun g : G => π g = a), a := by
      apply Finset.prod_congr rfl
      intro g hg
      exact (Finset.mem_filter.mp hg).2
    _ = _ := by rw [Finset.prod_const, hc]

theorem allowed_even (h : Even (Nat.card (commutator G))) (y : G) :
    allowed y ↔ y ∈ commutator G := by
  obtain ⟨m, hm⟩ := h
  unfold allowed
  rw [ab_prod, hm, ← two_mul, pow_mul, abelian_prod_sq, one_pow]
  exact (MonoidHom.mem_ker (f := Abelianization.of)).symm.trans (by rw [Abelianization.ker_of])

private theorem allowed_forward {U V : Type*} [Group U] [Fintype U] [Group V] [Fintype V]
      (ψ : U ≃* V) (x : U) (hx : allowed x) : allowed (ψ x) := by
    have h := congrArg (Abelianization.lift (Abelianization.of.comp ψ.toMonoidHom))
      (show Abelianization.of x = _ from hx)
    rw [map_prod] at h
    simp only [Abelianization.lift_apply_of, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at h
    exact h.trans (Fintype.prod_equiv ψ.toEquiv _ _ fun _ => rfl)

theorem allowed_iso (φ : G ≃* K) (y : G) : allowed (φ y) ↔ allowed y := by
  exact ⟨fun h => by simpa using allowed_forward φ.symm _ h, allowed_forward φ y⟩

private theorem card_aux (A : Type*) [Group A] [Fintype A] :
      Nat.card (commutator A) = Nat.card {y : A // allowed y} :=
    Nat.card_congr (cosetEquiv (Fintype.equivFin A).symm)

theorem derived_card_iso (φ : G ≃* K) :
    Nat.card (commutator G) = Nat.card (commutator K) := by
  rw [card_aux G, card_aux K]
  exact Nat.card_congr (φ.toEquiv.subtypeEquiv (fun y => (allowed_iso φ y).symm))

variable [DecidableEq G] [DecidableEq K]

theorem point_iso (φ : G ≃* K) (x : G) : point (φ x) = point x := by
  unfold point
  rw [prob_iso, derived_card_iso φ]

theorem D_iso (φ : G ≃* K) : D G = D K := by
  apply le_antisymm
  · refine D_le.mpr fun x hx => ?_
    rw [← point_iso φ]
    exact point_le ((allowed_iso φ x).mpr hx)
  · refine D_le.mpr fun y hy => ?_
    rw [← point_iso φ.symm]
    exact point_le ((allowed_iso φ.symm y).mpr hy)

theorem prob_sum_allowed :
    ∑ y ∈ Finset.univ.filter (allowed (G := G)), prob y = 1 := by
  rw [← prob_total (G := G)]
  exact Finset.sum_subset (Finset.filter_subset _ _) fun y hy h =>
    prob_zero fun he => h <| Finset.mem_filter.mpr ⟨hy, he⟩

end TotalProduct
