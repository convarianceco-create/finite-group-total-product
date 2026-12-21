module

public import Proof.WGProjectiveIcosahedral
public import Mathlib.GroupTheory.IndexNormal

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Two generators of orders two and three whose product has order five. -/
namespace TotalProduct.ProjectiveOrbits

open Equiv

private def two : alternatingGroup (Fin 5) :=
  ⟨swap 0 1 * swap 2 3, by
    simp [Perm.mem_alternatingGroup,show (0 : Fin 5) ≠ 1 by decide,
      show (2 : Fin 5) ≠ 3 by decide]⟩

private def three : alternatingGroup (Fin 5) :=
  ⟨swap 1 2 * swap 1 4, by
    simp [Perm.mem_alternatingGroup,show (1 : Fin 5) ≠ 2 by decide,
      show (1 : Fin 5) ≠ 4 by decide]⟩

private theorem two_order : orderOf two = 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime (by decide +kernel) (by decide +kernel)

private theorem three_order : orderOf three = 3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact orderOf_eq_prime (by decide +kernel) (by decide +kernel)

private theorem product_order : orderOf (two * three) = 5 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact orderOf_eq_prime (by decide +kernel) (by decide +kernel)

private theorem generated : Subgroup.closure {two,three} = ⊤ := by
  let K := alternatingGroup (Fin 5)
  let H : Subgroup K := Subgroup.closure {two,three}
  have hK : Nat.card K = 60 := by
    change Nat.card (alternatingGroup (Fin 5)) = 60
    rw [nat_card_alternatingGroup,Nat.card_eq_fintype_card,Fintype.card_fin]
    decide
  let a : H := ⟨two, Subgroup.subset_closure (by simp)⟩
  let b : H := ⟨three, Subgroup.subset_closure (by simp)⟩
  have h₂ : 2 ∣ Nat.card H := by
    have h := orderOf_dvd_natCard a
    rwa [← Subgroup.orderOf_coe, show (a : K) = two from rfl, two_order] at h
  have h₃ : 3 ∣ Nat.card H := by
    have h := orderOf_dvd_natCard b
    rwa [← Subgroup.orderOf_coe, show (b : K) = three from rfl, three_order] at h
  have h₅ : 5 ∣ Nat.card H := by
    have h := orderOf_dvd_natCard (a*b)
    rwa [← Subgroup.orderOf_coe, show (↑(a*b) : K) = two*three from rfl, product_order] at h
  have hi := H.index_mul_card
  change H.index * Nat.card H = Nat.card K at hi
  rw [hK] at hi
  have hc : Nat.card H ∣ 60 := hK ▸ H.card_subgroup_dvd_card
  have hcheck : ∀ i : Fin 61, i.val ∣ 60 → 2 ∣ i.val → 3 ∣ i.val → 5 ∣ i.val →
      i.val = 30 ∨ i.val = 60 := by decide +kernel
  rcases hcheck ⟨Nat.card H,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hc)⟩ hc h₂ h₃ h₅ with h | h
  · change Nat.card H = 30 at h
    have hindex : H.index = 2 := by rw [h] at hi; omega
    let : H.Normal := Subgroup.normal_of_index_eq_two hindex
    let : IsSimpleGroup K := alternatingGroup.isSimpleGroup (by simp)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H with hbot | htop
    · have hb : Nat.card H = 1 := (Subgroup.eq_bot_iff_card H).mp hbot
      omega
    · exact htop
  · exact Subgroup.eq_top_of_card_eq H (h.trans hK.symm)

theorem generators_of_alternating_five {K : Type*} [Group K]
    (e : K ≃* alternatingGroup (Fin 5)) :
    ∃ a b : K, orderOf a = 2 ∧ orderOf b = 3 ∧ orderOf (a*b) = 5 ∧
      Subgroup.closure {a,b} = ⊤ := by
  refine ⟨e.symm two,e.symm three,by rw [e.symm.orderOf_eq,two_order],
    by rw [e.symm.orderOf_eq,three_order],by rw [← map_mul,e.symm.orderOf_eq,product_order],?_⟩
  have h := congrArg (Subgroup.map e.symm.toMonoidHom) generated
  rw [MonoidHom.map_closure,Subgroup.map_top_of_surjective _ e.symm.surjective] at h
  simpa using h

end TotalProduct.ProjectiveOrbits

#print axioms TotalProduct.ProjectiveOrbits.generators_of_alternating_five
