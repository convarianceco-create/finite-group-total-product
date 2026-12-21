module

public import Proof.WGProjectiveDegree
public import Mathlib.GroupTheory.Sylow

@[expose] public section

/-! Normal forms of the nonabelian group of order 21 in the degree-three case. -/
noncomputable section

namespace TotalProduct.Irrep
variable {G : Type*} [Group G] [Fintype G] (Y : Irrep G)

theorem three_order21_letters (hd : Y.d = 3) (hn : Fintype.card G = 21) :
    ∃ a b : G, orderOf a = 7 ∧ orderOf b = 3 ∧ b⁻¹ * a * b = a^2 ∧
      Function.Bijective (fun (i : Fin 7 × Fin 3) => a^i.1.val * b^i.2.val) := by
  classical
  have hs : Y.scalarSubgroup = ⊥ := by
    rcases Y.projective_card_three_small hd (Or.inr (Or.inl hn)) with h | h
    · exact (Subgroup.eq_bot_iff_card _).mpr h.1
    · omega
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let P : Sylow 7 G := Classical.choice inferInstance
  let H : Subgroup G := P.1
  have hn' : Nat.card G = 21 := Nat.card_eq_fintype_card.trans hn
  have h7 : Nat.card H = 7 := by
    change Nat.card P = 7
    rw [P.card_eq_multiplicity, hn']
    decide +kernel
  have hi : P.index = 3 := by
    have h := P.1.index_mul_card
    change P.index * Nat.card H = Nat.card G at h
    rw [h7, hn'] at h
    omega
  have hP : Nat.card (Sylow 7 G) = 1 := by
    have hdiv := hi ▸ P.card_dvd_index
    have hm := card_sylow_modEq_one 7 G
    rcases (Nat.dvd_prime Nat.prime_three).mp hdiv with h | h
    · exact h
    · rw [h] at hm
      exact ((by decide : ¬ 3 ≡ 1 [MOD 7]) hm).elim
  have : Subsingleton (Sylow 7 G) := (Nat.card_eq_one_iff_unique.mp hP).1
  let : H.Normal := P.normal_of_subsingleton
  obtain ⟨a, haH⟩ := exists_prime_orderOf_dvd_card' (G := H) 7 (by rw [h7])
  have ha : orderOf (a : G) = 7 :=
    (orderOf_injective H.subtype Subtype.val_injective a).trans haH
  let p := QuotientGroup.mk' H
  have hpa : p (a : G) = 1 := (QuotientGroup.eq_one_iff _).mpr a.property
  have hpOrd (b : G) (hb : orderOf b = 3) : orderOf (p b) = 3 := by
    have hv : orderOf (p b) ∣ 3 := hb ▸ orderOf_map_dvd p b
    apply ((Nat.dvd_prime Nat.prime_three).mp hv).resolve_left
    intro he
    have hmem : b ∈ H := (QuotientGroup.eq_one_iff _).mp (orderOf_eq_one_iff.mp he)
    have hO := orderOf_dvd_natCard (⟨b,hmem⟩ : H)
    have hB := orderOf_injective H.subtype Subtype.val_injective (⟨b,hmem⟩ : H)
    change orderOf b = _ at hB
    rw [← hB, hb, h7] at hO
    exact (by decide : ¬ 3 ∣ 7) hO
  have hinjA : Function.Injective (fun i : Fin 7 => (a : G)^i.val) := by
    intro i j h
    rw [pow_inj_mod, ha, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at h
    exact Fin.ext h
  have labels (b : G) (hb : orderOf b = 3) :
      Function.Bijective (fun (i : Fin 7 × Fin 3) => (a : G)^i.1.val * b^i.2.val) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by simp [hn]⟩
    intro i j h
    have hq := congrArg p h
    simp only [map_mul, map_pow, hpa, one_pow, one_mul] at hq
    rw [pow_inj_mod, hpOrd b hb, Nat.mod_eq_of_lt i.2.isLt, Nat.mod_eq_of_lt j.2.isLt] at hq
    have hk : i.2 = j.2 := Fin.ext hq
    apply Prod.ext _ hk
    apply hinjA
    change (a : G)^i.1.val * b^i.2.val = (a : G)^j.1.val * b^j.2.val at h
    rw [hk] at h
    exact mul_right_cancel h
  obtain ⟨b,hb⟩ := exists_prime_orderOf_dvd_card 3 (by rw [hn]; decide)
  let : Fintype H := Fintype.ofFinite H
  let apow (i : Fin 7) : H := a^i.val
  have apow_surj : Function.Surjective apow :=
    ((Fintype.bijective_iff_injective_and_card apow).mpr
      ⟨fun i j e => hinjA (congrArg Subtype.val e),
        by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, h7]⟩).2
  obtain ⟨i, hi⟩ := apow_surj (MulAut.conjNormal b a)
  let φ := MulAut.conj b
  have hφ : φ (a : G) = (a : G)^i.val := (congrArg Subtype.val hi).symm
  have hφ₂ : φ (φ (a : G)) = (a : G)^(i.val*i.val) := by
    rw [hφ, map_pow, hφ, pow_mul]
  have hφ₃ : φ (φ (φ (a : G))) = (a : G)^(i.val*i.val*i.val) := by
    rw [hφ₂, map_pow, hφ, ← pow_mul, ← Nat.mul_assoc]
  have hb₃ : b^3 = 1 := hb ▸ pow_orderOf_eq_one b
  have hφpow : φ^3 = 1 := by
    dsimp only [φ]
    rw [← map_pow, hb₃, map_one]
  have hpow : (a : G)^(i.val*i.val*i.val) = (a : G)^1 := by
    rw [← hφ₃, pow_one]
    exact congrArg (fun φ' : MulAut G => φ' (a : G)) hφpow
  have hm := (pow_inj_mod.mp hpow)
  rw [ha] at hm
  have hcases : i = 1 ∨ i = 2 ∨ i = 4 :=
    (show ∀ i : Fin 7, (i.val*i.val*i.val)%7 = 1%7 → i = 1 ∨ i = 2 ∨ i = 4 by decide) i hm
  have hbInv : b⁻¹ = b^2 := by
    apply (eq_inv_of_mul_eq_one_right ?_).symm
    rw [← pow_succ']
    exact hb₃
  rcases hcases with h1 | h2 | h4
  · rw [h1] at hφ
    change b * (a : G) * b⁻¹ = (a : G)^1 at hφ
    rw [pow_one] at hφ
    have hc : Commute b (a : G) := by
      change b * (a : G) = (a : G) * b
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using congrArg (fun x => x*b) hφ
    have hC : (a : G) ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro g
      obtain ⟨⟨j,k⟩,rfl⟩ := (labels b hb).2 g
      exact (((Commute.refl (a : G)).pow_left j.val).mul_left (hc.pow_left k.val)).eq
    have hsc := (Y.mem_scalarSubgroup_iff (a : G)).mpr
      (Y.scalar_of_commutes (fun g => (show Commute (a : G) g from (Subgroup.mem_center_iff.mp hC g).symm).map Y.ρ))
    rw [hs, Subgroup.mem_bot] at hsc
    rw [hsc, orderOf_one] at ha
    omega
  · have hb' : orderOf b⁻¹ = 3 := (orderOf_inv b).trans hb
    have hv : b * (a : G) * b⁻¹ = (a : G)^2 := by
      change b * (a : G) * b⁻¹ = (a : G)^i.val at hφ
      simpa [h2] using hφ
    exact ⟨a, b⁻¹, ha, hb', by simpa only [inv_inv] using hv, labels _ hb'⟩
  · have hv : (MulAut.conj b⁻¹) (a : G) = (a : G)^2 := by
      rw [hbInv, map_pow]
      change φ (φ (a : G)) = _
      rw [hφ₂, h4, pow_inj_mod, ha]
      decide +kernel
    exact ⟨a, b, ha, hb, by simpa only [MulAut.conj_apply, inv_inv] using hv, labels _ hb⟩

end TotalProduct.Irrep

#print axioms TotalProduct.Irrep.three_order21_letters
