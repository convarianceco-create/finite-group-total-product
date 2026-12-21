module

public import Proof.WGThreeOrder24Structure
public import Mathlib.GroupTheory.SpecificGroups.Alternating

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The degree-three character of an order-24 group on its derived subgroup. -/
namespace TP144.Rot.Symmetric
open TotalProduct Finset
open scoped commutatorElement

private abbrev S₄ := Equiv.Perm (Fin 4)
private abbrev sg := Equiv.Perm.sign (α := Fin 4)
private def doubleSwap : S₄ := Equiv.swap 0 1 * Equiv.swap 2 3
private def cycleThree : S₄ := Equiv.swap 1 2 * Equiv.swap 2 3

private def kleinCondition (p : S₄) : Prop := sg p = 1 ∧ p^2 = 1
private instance (p : S₄) : Decidable (kleinCondition p) := inferInstanceAs (Decidable (_ ∧ _))

private def klein : Subgroup S₄ where
  carrier := Set.ofPred kleinCondition
  one_mem' := by change kleinCondition 1; decide +kernel
  mul_mem' := by
    exact (show ∀ p q, kleinCondition p → kleinCondition q → kleinCondition (p*q) by decide +kernel) _ _
  inv_mem' := by
    exact (show ∀ p, kleinCondition p → kleinCondition p⁻¹ by decide +kernel) _

private instance : klein.Normal where
  conj_mem p hp q :=
    (show ∀ p q, kleinCondition p → kleinCondition (q*p*q⁻¹) by decide +kernel) p q hp

private instance : DecidablePred (· ∈ klein) := fun p => inferInstanceAs (Decidable (kleinCondition p))

private theorem card_klein : Nat.card klein = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

private theorem double_conjugate : ∀ p : S₄, kleinCondition p → p ≠ 1 →
    ∃ k : S₄, k*p*k⁻¹ = doubleSwap := by decide +kernel

private theorem cycle_conjugate : ∀ p : S₄, sg p = 1 → p^2 ≠ 1 →
    ∃ k : S₄, k*p*k⁻¹ = cycleThree := by decide +kernel

theorem commutator_perm_four : commutator S₄ = alternatingGroup (Fin 4) := by
  apply le_antisymm (Abelianization.commutator_subset_ker sg)
  intro p hp
  have h : ∀ p : S₄, sg p = 1 → ∃ a b : S₄, ⁅a,b⁆ = p := by decide +kernel
  obtain ⟨a,b,rfl⟩ := h p (Equiv.Perm.mem_alternatingGroup.mp hp)
  rw [commutator_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

noncomputable section

variable {G : Type*} [Group G] [Fintype G] (Y : Irrep G)

theorem symmetric_derived_character (hd : Y.d = 3)
    (e : G ≃* S₄) (hs : Nat.card Y.scalarSubgroup = 1) :
    Nat.card (commutator G) = 12 ∧
      ∀ g ∈ commutator G, Y.χ g =
        if e g = 1 then 3 else if (e g)^2 = 1 then -1 else 0 := by
  classical
  let D := commutator G
  have hmap : D.map e.toMonoidHom = alternatingGroup (Fin 4) :=
    (map_commutator_of_surjective e.surjective).trans commutator_perm_four
  let d := (e.subgroupMap D).trans (MulEquiv.subgroupCongr hmap)
  have h12 : Nat.card D = 12 := by
    rw [Nat.card_congr d.toEquiv, Nat.card_eq_fintype_card, card_alternatingGroup]
    decide +kernel
  have hmem (g : G) : g ∈ D ↔ sg (e g) = 1 := by
    rw [← Equiv.Perm.mem_alternatingGroup, ← hmap]
    constructor
    · exact Subgroup.mem_map_of_mem e.toMonoidHom
    · rintro ⟨u, hu, he⟩
      exact e.injective he ▸ hu
  let H := klein.comap e.toMonoidHom
  have hHD : H ≤ D := fun g hg => (hmem g).mpr (show kleinCondition (e g) from hg).1
  let h : H ≃ klein := Equiv.subtypeEquiv e.toEquiv (fun _ => Iff.rfl)
  have h4 : Nat.card H = 4 := (Nat.card_congr h).trans card_klein
  let : Fintype H := Fintype.ofFinite H
  let : Fintype D := Fintype.ofFinite D
  let : H.Normal := (inferInstance : klein.Normal).comap e.toMonoidHom
  have hcardH : Fintype.card H = 4 := Nat.card_eq_fintype_card.symm.trans h4
  have hcardD : Fintype.card D = 12 := Nat.card_eq_fintype_card.symm.trans h12
  let C (p : S₄) := Y.χ (e.symm p)
  have hconj (p q : S₄) (hc : ∃ k, k*p*k⁻¹ = q) : C p = C q := by
    obtain ⟨k,rfl⟩ := hc
    unfold C
    rw [map_mul, map_mul, map_inv]
    exact (Y.ρ.char_conj (e.symm p) (e.symm k)).symm
  have hK (g : H) (hg : g ≠ 1) : Y.χ (g : G) = C doubleSwap := by
    have hne : e (g : G) ≠ 1 := fun he => hg (Subtype.ext (e.injective (he.trans e.map_one.symm)))
    simpa only [C, MulEquiv.symm_apply_apply] using
      hconj (e (g : G)) doubleSwap (double_conjugate _ g.property hne)
  have hsumH : ∑ g : H, Y.χ (g : G) = 0 := by
    apply Y.char_sum_normal_eq_zero
    have : Nontrivial H := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨g,hg⟩ := exists_ne (1 : H)
    refine ⟨g, fun he => hg (Subtype.ext ?_)⟩
    have hm := (Y.mem_scalarSubgroup_iff (g : G)).mpr ⟨1, by rw [one_smul, he]⟩
    rwa [(Subgroup.eq_bot_iff_card _).mpr hs, Subgroup.mem_bot] at hm
  have hdbl : C doubleSwap = -1 := by
    have h := sum_erase_add (s := (univ : Finset H)) (fun g => Y.χ (g : G)) (mem_univ (1 : H))
    have he : (∑ g ∈ (univ : Finset H).erase 1, Y.χ (g : G)) =
        ∑ _g ∈ (univ : Finset H).erase 1, C doubleSwap :=
      sum_congr rfl fun g hg => hK g (mem_erase.mp hg).1
    rw [he, sum_const, card_erase_of_mem (mem_univ _), card_univ, hcardH, hsumH] at h
    simp only [Subgroup.coe_one, Irrep.χ_one, hd, Nat.cast_ofNat, nsmul_eq_mul] at h
    linear_combination h / 3
  let inclusion : H ↪ D := ⟨fun x => ⟨x, hHD x.property⟩, fun _ _ he => Subtype.ext (congrArg (fun x : D => (x : G)) he)⟩
  let S : Finset D := (univ : Finset H).map inclusion
  have hsumS : ∑ g ∈ S, Y.χ (g : G) = 0 := by
    rw [show S = univ.map inclusion from rfl, sum_map]
    exact hsumH
  have hcardS : S.card = 4 := by rw [show S = univ.map inclusion from rfl, card_map, card_univ, hcardH]
  have hcardSc : Sᶜ.card = 8 := by rw [card_compl, hcardS, hcardD]
  have hcycle : C cycleThree = 0 := by
    have ht (g : D) (hg : g ∈ Sᶜ) : Y.χ (g : G) = C cycleThree := by
      have he := (hmem _).mp g.property
      have hg' : (e (g : G)) ^ 2 ≠ 1 := by
        intro he'
        have hKmem : (g : G) ∈ H := ⟨he, he'⟩
        exact (mem_compl.mp hg) (mem_map.mpr ⟨⟨g,hKmem⟩, mem_univ _, Subtype.ext rfl⟩)
      simpa only [C, MulEquiv.symm_apply_apply] using
        hconj (e (g : G)) cycleThree (cycle_conjugate _ he hg')
    have hsum := S.sum_add_sum_compl (fun g => Y.χ (g : G))
    have hT : (∑ g ∈ Sᶜ, Y.χ (g : G)) = ∑ _g ∈ Sᶜ, C cycleThree := sum_congr rfl ht
    have hz : ∑ g : D, Y.χ (g : G) = 0 := by
      simpa [one_mul, hd] using Y.sum_commutator (1 : G)
    rw [hsumS, hT, sum_const, hcardSc, hz] at hsum
    simp only [zero_add, nsmul_eq_mul, Nat.cast_ofNat] at hsum
    linear_combination hsum / 8
  refine ⟨h12, fun g hg => ?_⟩
  by_cases h1 : e g = 1
  · have he : g = 1 := e.injective (h1.trans e.map_one.symm)
    simp [he, hd]
  rw [ite_eq_right h1]
  have he := (hmem g).mp hg
  by_cases h2 : (e g)^2 = 1
  · rw [ite_eq_left h2, ← hdbl]
    simpa only [C, MulEquiv.symm_apply_apply] using hconj (e g) doubleSwap (double_conjugate _ ⟨he,h2⟩ h1)
  · rw [ite_eq_right h2, ← hcycle]
    simpa only [C, MulEquiv.symm_apply_apply] using hconj (e g) cycleThree (cycle_conjugate _ he h2)

end

end TP144.Rot.Symmetric

#print axioms TP144.Rot.Symmetric.commutator_perm_four
#print axioms TP144.Rot.Symmetric.symmetric_derived_character
