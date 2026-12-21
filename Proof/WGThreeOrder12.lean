module

public import Proof.WGProjectiveDegree
public import Proof.WGThreeOrder18
public import Proof.Saturation
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.SpecificGroups.Alternating

@[expose] public section

/-! Character and derived-subgroup data for the degree-three case at order 12. -/
noncomputable section
open Finset
open scoped IsMulCommutative

namespace TotalProduct.Irrep
open TensorTest OrdinaryEstimates

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (Y : Irrep G)

theorem three_order12_character (hd : Y.d = 3) (hn : Fintype.card G = 12) :
    Nat.card (commutator G) = 4 ∧
    ∀ g : commutator G, Y.χ (g : G) = if g = 1 then 3 else -1 := by
  classical
  obtain ⟨ι, inst, R, hsum, hr⟩ := regular_decomp G
  have hdeg (Z : Irrep G) : Z.d = 1 ∨ Z.d = 3 := by
    by_contra! hc
    have hZ := Z.d_pos
    have hm := Nat.pow_le_pow_left (by omega : 2 ≤ Z.d) 2
    have hY := weight_lower R hr Y
    have hZ' := weight_lower R hr Z
    have h : weight R 3 + weight R Z.d ≤ Fintype.card G := by
      rw [← hsum, weight, weight, ← sum_add_distrib]
      apply sum_le_sum
      intro i _
      split_ifs <;> omega
    rw [hd] at hY
    omega
  let S : Finset ι := univ.filter (fun i => (R i).χ = Y.χ)
  have hs : S.card = 3 := (regular_character_multiplicity R hr Y).trans hd
  have hde (i : ι) (hi : i ∈ S) : (R i).d = 3 :=
    (degree_eq (mem_filter.mp hi).2).trans hd
  have hout (i : ι) (hi : i ∈ Sᶜ) : (R i).d = 1 := by
    rcases hdeg (R i) with h | h
    · exact h
    have hne : (R i).χ ≠ Y.χ := by simpa [S] using hi
    let T : Finset ι := univ.filter (fun j => (R j).χ = (R i).χ)
    have ht : T.card = 3 := (regular_character_multiplicity R hr (R i)).trans h
    have hdis : Disjoint S T := by
      refine disjoint_left.mpr fun j hj hj' => hne ?_
      exact (mem_filter.mp hj').2.symm.trans (mem_filter.mp hj).2
    have h9 : ∑ j ∈ S, (R j).d = 9 := by
      rw [sum_congr rfl hde, sum_const, hs]
      decide
    have h9' : ∑ j ∈ T, (R j).d = 9 := by
      rw [sum_congr rfl (fun j hj => (degree_eq (mem_filter.mp hj).2).trans h),
        sum_const, ht]
      decide
    have hh := sum_le_sum_of_subset_of_nonneg (subset_univ (S ∪ T))
      (fun j _ _ => Nat.zero_le (R j).d)
    rw [sum_union hdis, h9, h9', hsum, hn] at hh
    omega
  have hcomp : Sᶜ.card = 3 := by
    have h := S.sum_add_sum_compl (fun i => (R i).d)
    rw [sum_congr rfl hde, sum_congr rfl hout, sum_const, sum_const] at h
    simp [hs, hsum, hn] at h
    omega
  have hl : linCount R = 3 := by
    have ha : (∑ i ∈ S, if (R i).d = 1 then (1 : ℕ) else 0) = 0 :=
      sum_eq_zero fun i hi => by simp [hde i hi]
    have hb : (∑ i ∈ Sᶜ, if (R i).d = 1 then (1 : ℕ) else 0) = 3 := by
      rw [sum_congr rfl (fun i hi => ite_eq_left (hout i hi)), sum_const, hcomp]
      decide
    have h := S.sum_add_sum_compl (fun i => if (R i).d = 1 then (1 : ℕ) else 0)
    rw [ha, hb, zero_add] at h
    exact h.symm
  have hc := linear_count R hr
  rw [hl, hn] at hc
  refine ⟨by omega, fun g => ?_⟩
  by_cases h : g = 1
  · simp [h, hd]
  have hne : (g : G) ≠ 1 := fun he => h (Subtype.ext he)
  have hc := S.sum_add_sum_compl (fun i => (R i).χ (g : G))
  have hc₁ : ∑ i ∈ S, (R i).χ (g : G) = 3 * Y.χ (g : G) := by
    rw [sum_congr rfl (fun i hi => congrFun (mem_filter.mp hi).2 _), sum_const, hs]
    norm_num
  have hc₂ : ∑ i ∈ Sᶜ, (R i).χ (g : G) = 3 := by
    rw [sum_congr rfl (fun i hi => linear_restriction (R i) (hout i hi) g), sum_const, hcomp]
    norm_num
  rw [hc₁, hc₂, hr, ite_eq_right hne] at hc
  rw [ite_eq_right h]
  linear_combination hc / 3

theorem three_order12_derived_sq (hd : Y.d = 3) (hn : Fintype.card G = 12)
    (g : commutator G) : g ^ 2 = 1 := by
  obtain ⟨h4, _⟩ := Y.three_order12_character hd hn
  let H := commutator G
  have hi : H.index = 3 := by
    have h := H.index_mul_card
    change H.index * Nat.card H = Nat.card G at h
    rw [show Nat.card H = 4 from h4, Nat.card_eq_fintype_card, hn] at h
    omega
  have hc : Nat.card Y.scalarSubgroup = 1 := by
    rcases Y.projective_card_three_small hd (Or.inl hn) with h | h
    · exact h.1
    · omega
  have hcyc : ¬ IsCyclic H := by
    intro h
    let : IsCyclic H := h
    let φ : G →* MulAut H := MulAut.conjNormal
    have hle : H ≤ φ.ker := by
      intro k hk
      change φ k = 1
      ext x
      let k' : H := ⟨k, hk⟩
      change ((k' * x * k'⁻¹ : H) : G) = (x : G)
      apply congrArg Subtype.val
      rw [mul_comm k' x, mul_assoc, mul_inv_cancel, mul_one]
    have hdiv := Subgroup.index_dvd_of_le hle
    rw [Subgroup.index_ker, hi] at hdiv
    have hAut : Nat.card (MulAut H) = 2 := by rw [IsCyclic.card_mulAut, show Nat.card H = 4 from h4]; decide +kernel
    have h1 := Nat.eq_one_of_dvd_coprimes (k := Nat.card φ.range)
      (show Nat.Coprime 3 2 by decide) hdiv (hAut ▸ φ.range.card_subgroup_dvd_card)
    have hsub := (Nat.card_eq_one_iff_unique.mp h1).1
    have hcen : H ≤ Subgroup.center G := by
      intro x hx
      rw [Subgroup.mem_center_iff]
      intro k
      have he : φ k = 1 := congrArg Subtype.val (hsub.elim (φ.rangeRestrict k) 1)
      have hx' : k * x * k⁻¹ = x := by
        simpa only [φ, MulAut.conjNormal_apply, MulAut.one_apply] using
          congrArg (fun m : MulAut H => (m ⟨x, hx⟩ : G)) he
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using congrArg (fun y => y*k) hx'
    have hs : H ≤ Y.scalarSubgroup :=
      fun x hx => (Y.mem_scalarSubgroup_iff x).mpr (Y.scalar_of_center (hcen hx))
    have hle := Subgroup.card_le_of_le hs
    change Nat.card H ≤ Nat.card Y.scalarSubgroup at hle
    rw [show Nat.card H = 4 from h4, hc] at hle
    omega
  have hdvd : orderOf g ∣ 4 := h4 ▸ orderOf_dvd_natCard g
  have hne : orderOf g ≠ 4 := fun h => hcyc (isCyclic_of_orderOf_eq_card g (h.trans h4.symm))
  have hle : orderOf g ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have h₂ : orderOf g ∣ 2 :=
    (show ∀ n : Fin 5, n.val ∣ 4 → n.val ≠ 4 → n.val ∣ 2 by decide)
      ⟨orderOf g, by omega⟩ hdvd hne
  exact orderOf_dvd_iff_pow_eq_one.mp h₂

theorem three_bias_order12 (hd : Y.d = 3) (hn : Fintype.card G = 12) :
    Y.bias = (4 * (prob (1 : G) : ℂ) - 1) / 3 := by
  obtain ⟨hc, hχ⟩ := Y.three_order12_character hd hn
  have he : Even (Nat.card (commutator G)) := hc ▸ (by decide : Even 4)
  have ho (e : Ordering G) :
      Y.χ (outcome e) = 4 * (if outcome e = 1 then (1 : ℂ) else 0) - 1 := by
    let g : commutator G := ⟨outcome e, (allowed_even he _).mp (outcome_allowed e)⟩
    have hg : g = 1 ↔ outcome e = 1 := Subtype.ext_iff
    change Y.χ (g : G) = _
    simp only [hχ g, hg]
    split_ifs <;> norm_num
  have hways : (∑ e : Ordering G, if outcome e = 1 then (1 : ℂ) else 0) = (ways (1 : G) : ℂ) := by
    simp only [ways_sum, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Irrep.bias, hd]
  simp only [ho, sum_sub_distrib, ← mul_sum, hways, sum_const, card_univ, orders_card,
    nsmul_eq_mul, mul_one, prob, Complex.ofReal_div, Complex.ofReal_natCast, Nat.cast_ofNat]
  have hf : ((Fintype.card G).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hf]

theorem three_order12_alternating (hd : Y.d = 3) (hn : Fintype.card G = 12) :
    Nonempty (G ≃* alternatingGroup (Fin 4)) := by
  classical
  obtain ⟨hc, _⟩ := Y.three_order12_character hd hn
  have hn' : Nat.card G = 12 := (Nat.card_eq_fintype_card).trans hn
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let P : Sylow 3 G := Classical.choice inferInstance
  let K : Subgroup G := P.1
  have hk : Nat.card K = 3 := by
    change Nat.card P = 3
    rw [P.card_eq_multiplicity, hn']
    decide +kernel
  have hi : K.index = 4 := by
    have h := K.index_mul_card
    rw [hk, hn'] at h
    omega
  let N := K.normalCore
  have hN : Nat.card N = 1 := by
    have hdiv := Subgroup.card_dvd_of_le K.normalCore_le
    change Nat.card N ∣ Nat.card K at hdiv
    rw [hk] at hdiv
    rcases (Nat.dvd_prime Nat.prime_three).mp hdiv with h | h
    · exact h
    have hQ : Nat.card (G ⧸ N) = 4 := by
      have hh := N.index_mul_card
      rw [N.index_eq_card, h, hn'] at hh
      omega
    let : Fact (Nat.Prime 2) := ⟨by decide⟩
    let : IsMulCommutative (G ⧸ N) :=
      IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hQ
    have hle := Abelianization.commutator_subset_ker (QuotientGroup.mk' N)
    rw [QuotientGroup.ker_mk'] at hle
    have he := Subgroup.card_le_of_le hle
    omega
  let α := G ⧸ K
  let : Fintype α := Fintype.ofFinite _
  have hα : Fintype.card α = 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact K.index_eq_card.symm.trans hi
  let φ := MulAction.toPermHom G α
  have hφ : Function.Injective φ := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    rw [← K.normalCore_eq_ker, Subgroup.eq_bot_iff_card]
    exact hN
  let ψ := Equiv.Perm.sign.comp φ
  have hψ : ∀ g, ψ g = 1 := by
    have hdiv := Subgroup.index_dvd_of_le (Abelianization.commutator_subset_ker ψ)
    have hcidx : (commutator G).index = 3 := by
      have h := (commutator G).index_mul_card
      rw [hc, hn'] at h
      omega
    rw [Subgroup.index_ker, hcidx] at hdiv
    have hu : Nat.card ℤˣ = 2 := Nat.card_eq_fintype_card.trans Fintype.card_units_int
    have h1 := Nat.eq_one_of_dvd_coprimes (show Nat.Coprime 3 2 by decide)
      hdiv (hu ▸ ψ.range.card_subgroup_dvd_card)
    have hsub := (Nat.card_eq_one_iff_unique.mp h1).1
    exact fun g => congrArg Subtype.val (hsub.elim (ψ.rangeRestrict g) 1)
  let f : G →* alternatingGroup α :=
    φ.codRestrict (alternatingGroup α) (fun g => Equiv.Perm.mem_alternatingGroup.mpr (hψ g))
  have hf : Function.Injective f := fun _ _ h => hφ (congrArg Subtype.val h)
  have hcard : Fintype.card G = Fintype.card (alternatingGroup α) := by
    have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    rw [card_alternatingGroup, hα, hn]
    decide +kernel
  obtain ⟨e⟩ := (show Nonempty (G ≃* alternatingGroup α) from
    ⟨MulEquiv.ofBijective f ⟨hf, (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩ |>.2⟩⟩)
  let a : α ≃ Fin 4 := Fintype.equivOfCardEq (by simpa using hα)
  exact ⟨e.trans (Equiv.altCongrHom a)⟩

end TotalProduct.Irrep

#print axioms TotalProduct.Irrep.three_order12_character

#print axioms TotalProduct.Irrep.three_order12_derived_sq

#print axioms TotalProduct.Irrep.three_bias_order12

#print axioms TotalProduct.Irrep.three_order12_alternating
