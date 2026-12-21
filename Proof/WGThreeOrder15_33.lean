module

public import Proof.WGOrdinaryHigher
public import Proof.WGThreeOrder27
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section

/-! A central prime Sylow subgroup supplies the scalar letters at orders 15 and 33. -/

noncomputable section
open Finset

namespace TotalProduct.Irrep

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
theorem sylow_le_center {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (hp : 3 < p) (hcardP : Nat.card P = p) (hindex : P.index = 3)
    (hc : Nat.Coprime (Nat.card G) (p-1)) :
    P.1 ≤ Subgroup.center G := by
  classical
  have hd := P.card_dvd_index
  rw [hindex] at hd
  have hs : Nat.card (Sylow p G) = 1 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hd with h | h
    · exact h
    · have hm := card_sylow_modEq_one p G
      rw [h] at hm
      change 3 % p = 1 % p at hm
      rw [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt (by omega : 1 < p)] at hm
      omega
  have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp hs).1
  let := P.normal_of_subsingleton
  have : IsCyclic P := isCyclic_of_prime_card hcardP
  have hAut : Nat.card (MulAut P) = p-1 := by
    rw [IsCyclic.card_mulAut, hcardP, Nat.totient_prime (Fact.out : p.Prime)]
  let φ : G →* MulAut P := MulAut.conjNormal
  have hr : Nat.card φ.range = 1 :=
    Nat.eq_one_of_dvd_coprimes hc (Subgroup.card_range_dvd φ)
      (hAut ▸ φ.range.card_subgroup_dvd_card)
  have hsub := (Nat.card_eq_one_iff_unique.mp hr).1
  intro g hg
  rw [Subgroup.mem_center_iff]
  intro a
  have hφ : φ a = 1 := congrArg Subtype.val (hsub.elim (φ.rangeRestrict a) 1)
  have he : a * g * a⁻¹ = g := by
    have hh := congrArg (fun m : MulAut P => (m ⟨g,hg⟩ : G)) hφ
    simpa only [φ, MulAut.conjNormal_apply, MulAut.one_apply] using hh
  have e := congrArg (fun x => x*a) he
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using e

omit [DecidableEq G] in
private theorem three_center_letters (hn : Fintype.card G = 15 ∨ Fintype.card G = 33) :
    ∃ F : Finset G, F.card = 3 ∧ ∀ g ∈ F, g ∈ Subgroup.center G := by
  classical
  have hcenter {p : ℕ} (P : Sylow p G) (hp : 3 ≤ Nat.card P)
      (hP : P.1 ≤ Subgroup.center G) : 3 ≤ Fintype.card (Subgroup.center G) := by
    rw [← Nat.card_eq_fintype_card]
    exact hp.trans (Subgroup.card_le_of_le hP)
  have h : 3 ≤ Fintype.card (Subgroup.center G) := by
    rcases hn with h15 | h33
    · let : Fact (Nat.Prime 5) := ⟨by decide⟩
      let P : Sylow 5 G := Classical.choice inferInstance
      have hG : Nat.card G = 15 := (Nat.card_eq_fintype_card).trans h15
      have hp : Nat.card P = 5 := by rw [P.card_eq_multiplicity, hG]; decide +kernel
      have hi : P.index = 3 := by
        have he := P.1.index_mul_card
        change P.index * Nat.card P = Nat.card G at he
        rw [hp,hG] at he
        omega
      exact hcenter P (by omega) (sylow_le_center P (by decide) hp hi (by rw [hG]; decide))
    · let : Fact (Nat.Prime 11) := ⟨by decide⟩
      let P : Sylow 11 G := Classical.choice inferInstance
      have hG : Nat.card G = 33 := (Nat.card_eq_fintype_card).trans h33
      have hp : Nat.card P = 11 := by rw [P.card_eq_multiplicity, hG]; decide +kernel
      have hi : P.index = 3 := by
        have he := P.1.index_mul_card
        change P.index * Nat.card P = Nat.card G at he
        rw [hp,hG] at he
        omega
      exact hcenter P (by omega) (sylow_le_center P (by decide) hp hi (by rw [hG]; decide))
  obtain ⟨S,_,hS⟩ := exists_subset_card_eq (s := (univ : Finset (Subgroup.center G))) (by simpa using h)
  let e : Subgroup.center G ↪ G := ⟨Subtype.val, Subtype.val_injective⟩
  exact ⟨S.map e, (card_map e).trans hS, fun _ hg => by
    obtain ⟨a,_,rfl⟩ := mem_map.mp hg
    exact a.property⟩

theorem three_load_order15_or_33 (Y : Irrep G) (hd : Y.d = 3)
    (hn : Fintype.card G = 15 ∨ Fintype.card G = 33) : load Y < 2005/1000 := by
  obtain ⟨F,hF,hc⟩ := three_center_letters hn
  exact Y.three_load_with_three_scalars hd (by omega) F hF (fun g hg => Y.scalar_of_center (hc g hg))

end TotalProduct.Irrep

#print axioms TotalProduct.Irrep.three_load_order15_or_33
