module

public import Proof.WGThreeOrder24Scalar
public import Mathlib.GroupTheory.Sylow
public import Mathlib.RingTheory.Polynomial.RationalRoot

@[expose] public section

/-! The faithful projective degree-three case at order 24 has group S₄. -/
noncomputable section
open Finset

namespace TotalProduct.Irrep

variable {G : Type*} [Group G] (Y : Irrep G)

theorem char_sum_normal_eq_zero (H : Subgroup G) [H.Normal] [Fintype H]
    (h : ∃ g : H, Y.ρ (g : G) ≠ 1) : ∑ g : H, Y.χ (g : G) = 0 := by
  let σ : Representation ℂ H Y.V := Y.ρ.comp H.subtype
  let W : Subrepresentation Y.ρ :=
    ⟨σ.invariants, fun g _ hv => Y.ρ.le_comap_invariants H g hv⟩
  have hW : W ≠ ⊤ := by
    intro ht
    obtain ⟨g, hg⟩ := h
    apply hg
    ext v
    have hv : v ∈ W.toSubmodule := by rw [ht]; exact Submodule.mem_top
    exact (Representation.mem_invariants _ _).mp hv g
  have hbot : σ.invariants = ⊥ :=
    congrArg Subrepresentation.toSubmodule ((eq_bot_or_eq_top W).resolve_right hW)
  have hz : ∑ g : H, Y.ρ (g : G) = 0 := by
    ext v
    have hv : σ.norm v ∈ σ.invariants :=
      (Representation.mem_invariants _ _).mpr (fun g => σ.self_norm_apply g v)
    rw [hbot] at hv
    exact hv
  simp only [Irrep.χ, Representation.character, ← map_sum, hz, map_zero]

variable [Fintype G]

private theorem not_normal_card_three (hd : Y.d = 3) (hs : Y.scalarSubgroup = ⊥)
    (H : Subgroup G) [H.Normal] (hcard : Nat.card H = 3) : False := by
  classical
  let : Fintype H := Fintype.ofFinite H
  have hc : Fintype.card H = 3 := (Nat.card_eq_fintype_card (α := H)).symm.trans hcard
  have : Nontrivial H := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, ha⟩ := exists_ne (1 : H)
  have ha' : (a : G) ≠ 1 := fun h => ha (Subtype.ext h)
  have hor : orderOf a = 3 :=
    ((Nat.dvd_prime Nat.prime_three).mp (hcard ▸ orderOf_dvd_natCard a)).resolve_left
      (fun h => ha (orderOf_eq_one_iff.mp h))
  have hai : a⁻¹ ≠ 1 := fun h => ha (inv_eq_one.mp h)
  have had : a⁻¹ ≠ a := by
    intro h
    have e : orderOf a ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (by
      rw [pow_two]
      exact (congrArg (fun x => a*x) h.symm).trans (mul_inv_cancel _))
    rw [hor] at e
    exact (by decide : ¬ 3 ∣ 2) e
  have hall : (univ : Finset H) = {1, a, a⁻¹} := by
    symm
    apply eq_univ_of_card
    simp [Ne.symm ha, Ne.symm hai, Ne.symm had, hc]
  let φ := (MulAut.conjNormal : G →* MulAut H)
  obtain ⟨k, hk⟩ : ∃ k : G, φ k a = a⁻¹ := by
    by_contra! h
    have hfix (k : G) : φ k a = a := by
      have hi : φ k a ∈ (univ : Finset H) := mem_univ _
      rw [hall, mem_insert, mem_insert, mem_singleton] at hi
      exact (hi.resolve_left (fun he => ha ((φ k).injective (he.trans (map_one _).symm)))).resolve_right (h k)
    have hcenter : (a : G) ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro g
      have he : g * (a : G) * g⁻¹ = a := congrArg Subtype.val (hfix g)
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using congrArg (fun x => x*g) he
    have hm := (Y.mem_scalarSubgroup_iff (a : G)).mpr (Y.scalar_of_center hcenter)
    rw [hs, Subgroup.mem_bot] at hm
    exact ha' hm
  have hχ : Y.χ ((a : G)⁻¹) = Y.χ (a : G) := by
    have he : k * (a : G) * k⁻¹ = (a : G)⁻¹ := congrArg Subtype.val hk
    rw [← he]
    exact Y.ρ.char_conj (a : G) k
  have hρ : Y.ρ (a : G) ≠ 1 := by
    intro he
    have hm := (Y.mem_scalarSubgroup_iff (a : G)).mpr ⟨1, by rw [one_smul, he]⟩
    rw [hs, Subgroup.mem_bot] at hm
    exact ha' hm
  have ht := Y.char_sum_normal_eq_zero H ⟨a, hρ⟩
  change ∑ g ∈ (univ : Finset H), Y.χ (g : G) = 0 at ht
  rw [hall, sum_insert (by simp [Ne.symm ha, Ne.symm hai]),
    sum_insert (by simp [Ne.symm had]), sum_singleton] at ht
  simp [hd, hχ] at ht
  have hrat : Y.χ (a : G) = ((-3/2 : ℚ) : ℂ) := by
    push_cast
    linear_combination ht / 2
  have hInt : IsIntegral ℤ (((-3/2 : ℚ) : ℂ)) := hrat ▸ Y.ρ.isIntegral_character (a : G)
  obtain ⟨m, hm⟩ := hInt.mem_range_ratCast_iff.mp ⟨-3/2, rfl⟩
  have he : (m : ℚ) = -3/2 := by exact_mod_cast hm
  have hi : 2*m = -3 := by exact_mod_cast (show 2*(m : ℚ) = -3 by linarith)
  omega

private theorem le_center_of_normal_card_two (N : Subgroup G) [N.Normal]
    (hN : Nat.card N = 2) : N ≤ Subgroup.center G := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsCyclic N := isCyclic_of_prime_card hN
  have hAut : Nat.card (MulAut N) = 1 := by
    rw [IsCyclic.card_mulAut, hN]
    decide +kernel
  have hsub := (Nat.card_eq_one_iff_unique.mp hAut).1
  intro x hx
  rw [Subgroup.mem_center_iff]
  intro g
  have he : (MulAut.conjNormal g : MulAut N) = 1 := hsub.elim _ _
  have hg : g * x * g⁻¹ = x := congrArg (fun f : MulAut N => (f ⟨x,hx⟩ : G)) he
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using congrArg (fun a => a*g) hg

theorem three_order24_symmetric (hd : Y.d = 3) (hn : Fintype.card G = 24)
    (hs : Nat.card Y.scalarSubgroup = 1) : Nonempty (G ≃* Equiv.Perm (Fin 4)) := by
  classical
  have hsbot := (Subgroup.eq_bot_iff_card Y.scalarSubgroup).mpr hs
  have hn' : Nat.card G = 24 := Nat.card_eq_fintype_card.trans hn
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let P : Sylow 3 G := Classical.choice inferInstance
  have hp : Nat.card P = 3 := by rw [P.card_eq_multiplicity, hn']; decide +kernel
  have hi : P.index = 8 := by
    have h := P.1.index_mul_card
    change P.index * Nat.card P = Nat.card G at h
    rw [hp, hn'] at h
    omega
  have h4 : Nat.card (Sylow 3 G) = 4 := by
    have hdiv := hi ▸ P.card_dvd_index
    have hle := Nat.le_of_dvd (by decide : 0 < 8) hdiv
    have hcases : Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4 :=
      (show ∀ n : Fin 9, n.val ∣ 8 → n.val ≡ 1 [MOD 3] → n.val = 1 ∨ n.val = 4 by decide)
        ⟨Nat.card (Sylow 3 G), Nat.lt_succ_of_le hle⟩ hdiv (card_sylow_modEq_one 3 G)
    rcases hcases with he | he
    · have : Subsingleton (Sylow 3 G) := (Nat.card_eq_one_iff_unique.mp he).1
      let := P.normal_of_subsingleton
      exact (Y.not_normal_card_three hd hsbot P.1 hp).elim
    · exact he
  let f := MulAction.toPermHom G (Sylow 3 G)
  let N := f.ker
  have hnorm (Q : Sylow 3 G) : N ≤ Subgroup.normalizer (Q : Set G) := by
    intro g hg
    exact Sylow.smul_eq_iff_mem_normalizer.mp (congrArg (fun σ : Equiv.Perm (Sylow 3 G) => σ Q) hg)
  have h6 : Nat.card (Subgroup.normalizer (P : Set G)) = 6 := by
    have h := (Subgroup.normalizer (P : Set G)).index_mul_card
    rw [← P.card_eq_index_normalizer, h4, hn'] at h
    omega
  have hdN : Nat.card N ∣ 6 := h6 ▸ Subgroup.card_dvd_of_le (hnorm P)
  have h3N : ¬ 3 ∣ Nat.card N := by
    intro h3
    have hR : Nat.card f.range * Nat.card N = 24 := by
      rw [← Subgroup.index_ker, show f.ker = N from rfl, N.index_mul_card, hn']
    have hcop : Nat.Coprime 3 (Nat.card f.range) :=
      Nat.prime_three.coprime_iff_not_dvd.mpr (fun hdiv =>
        (by decide : ¬ 9 ∣ 24) (hR ▸ Nat.mul_dvd_mul hdiv h3))
    have hPN : (P : Subgroup G) ≤ N := by
      intro g hg
      let x : P := ⟨g, hg⟩
      have horder : orderOf x ∣ 3 := by
        have h := orderOf_dvd_natCard x
        change orderOf x ∣ Nat.card P at h
        rwa [hp] at h
      have ho : orderOf (f.rangeRestrict g) ∣ 3 :=
        (orderOf_map_dvd (f.rangeRestrict.comp P.1.subtype) x).trans horder
      have he := Nat.eq_one_of_dvd_coprimes hcop ho (orderOf_dvd_natCard (f.rangeRestrict g))
      exact congrArg Subtype.val (orderOf_eq_one_iff.mp he)
    have hQ (Q : Sylow 3 G) : Q = P := by
      apply Sylow.ext
      apply P.is_maximal' Q.isPGroup'
      apply P.isPGroup'.sylow_mem_fixedPoints_iff.mp
      exact (Subgroup.sylow_mem_fixedPoints_iff P.1).mpr (hPN.trans (hnorm Q))
    have : Subsingleton (Sylow 3 G) := ⟨fun Q R => (hQ Q).trans (hQ R).symm⟩
    have hc := Nat.card_of_subsingleton P
    omega
  have hN : Nat.card N = 1 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 6) hdN
    have he := (show ∀ n : Fin 7, n.val ∣ 6 → ¬3 ∣ n.val → n.val = 1 ∨ n.val = 2 by decide)
      ⟨Nat.card N, Nat.lt_succ_of_le hle⟩ hdN h3N
    rcases he with he | he
    · exact he
    · have hz := le_center_of_normal_card_two N he
      have hk : N ≤ Y.scalarSubgroup := fun g hg =>
        (Y.mem_scalarSubgroup_iff g).mpr (Y.scalar_of_center (hz hg))
      have hd := Subgroup.card_le_of_le hk
      omega
  have hf : Function.Injective f := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    exact (Subgroup.eq_bot_iff_card N).mpr hN
  let : Fintype (Sylow 3 G) := Fintype.ofFinite _
  have hS : Fintype.card (Sylow 3 G) = 4 := Nat.card_eq_fintype_card.symm.trans h4
  have hcard : Fintype.card G = Fintype.card (Equiv.Perm (Sylow 3 G)) := by
    rw [Fintype.card_perm, hS, hn]
    decide +kernel
  let e := MulEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩)
  let j : Sylow 3 G ≃ Fin 4 := Fintype.equivOfCardEq (by simpa using hS)
  exact ⟨e.trans j.permCongrHom⟩

end TotalProduct.Irrep

#print axioms TotalProduct.Irrep.char_sum_normal_eq_zero
#print axioms TotalProduct.Irrep.three_order24_symmetric
