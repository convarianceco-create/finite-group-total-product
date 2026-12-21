module

public import Proof.Fourier
public import Proof.TensorExclusion

@[expose] public section

/-!
# Equality in the tensor bound

This file uses the character test of TensorExclusion. In particular the
hypotheses involve no information about the order of the derived subgroup.
-/
noncomputable section
namespace TotalProduct.TensorTest
open Representation
open scoped Classical
universe u
variable {G : Type u} [Group G] [Fintype G]
    {ι : Type} [Fintype ι]

lemma ip_tensor (X Y Z : Irrep G) :
    ip (X.χ * Y.χ) Z.χ = (tensorEntry X Y Z : ℂ) :=
  (tensorEntry_character X Y Z).symm

lemma ip_self (X : Irrep G) : ip X.χ X.χ = 1 := by simp [ip_orth]

lemma tensor_list (X Y : Irrep G) :
    ∃ (κ : Type) (_ : Fintype κ) (L : κ → Irrep G),
      (∀ g, ∑ i, (L i).χ g = (X.χ * Y.χ) g) ∧
      (∑ i, (L i).d) = X.d * Y.d := by
  have hd : Module.finrank ℂ (TensorProduct ℂ X.V Y.V) = X.d * Y.d :=
    Module.finrank_tensorProduct
  have : Nontrivial (TensorProduct ℂ X.V Y.V) :=
    Module.finrank_pos_iff.mp (hd.symm ▸ Nat.mul_pos X.d_pos Y.d_pos)
  obtain ⟨κ, fκ, L, h⟩ := char_decomp _ _ hd (X.ρ.tprod Y.ρ)
  rw [Representation.char_tensor] at h
  refine ⟨κ,fκ,L,h,?_⟩
  have he := h 1
  change (∑ i, (L i).χ 1) = X.χ 1 * Y.χ 1 at he
  simp only [Irrep.χ_one] at he
  exact_mod_cast he

lemma ip_count {f : G → ℂ} (L : ι → Irrep G)
    (hl : ∀ g, ∑ i, (L i).χ g = f g) (Z : Irrep G) :
    ip f Z.χ = ((Finset.univ.filter (fun i => (L i).χ = Z.χ)).card : ℂ) := by
  rw [ip_decomp L f hl, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ip_orth]
  split <;> simp

lemma entry_positive (X Y : Irrep G) (L : ι → Irrep G)
    (hl : ∀ g, ∑ i, (L i).χ g = (X.χ * Y.χ) g) (j : ι) :
    tensorEntry X Y (L j) ≠ 0 := by
  have h := ip_count L hl (L j)
  rw [ip_tensor, Nat.cast_inj] at h
  rw [h]
  exact (Finset.card_pos.mpr ⟨j,by simp⟩).ne'

lemma norm_lower {f : G → ℂ} (L : ι → Irrep G)
    (hl : ∀ g, ∑ i, (L i).χ g = f g) (k : ℕ) (hk : ip f f = (k : ℂ)) :
    Fintype.card ι ≤ k := by
  rw [ip_decomp L f hl] at hk
  let c := fun i => (Finset.univ.filter (fun j => (L j).χ = (L i).χ)).card
  have he : (∑ i, c i) = k := by
    apply Nat.cast_injective (R := ℂ)
    rw [Nat.cast_sum, ← hk]
    exact Finset.sum_congr rfl fun i _ =>
      (ip_count L hl (L i)).symm.trans (ip_symm _ _)
  rw [← he, ← Finset.card_univ, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun i _ => Finset.card_pos.mpr ⟨i, by simp⟩

section Saturated
variable [DecidableEq G]
    (R : ι → Irrep G)
    (hr : ∀ g : G, (∑ i, (R i).χ g) =
       if g = 1 then (Fintype.card G : ℂ) else 0)
    (heq : 2 * (∑ i, if Tetra (R i) then (R i).d else 0) = Fintype.card G)

include hr heq in
private theorem sat_outside_idx (X : Irrep G) (hx : Tetra X) (i j : ι)
    (hi : ¬ Tetra (R i)) (hj : ¬ Tetra (R j)) : tensorEntry X (R i) (R j) = 0 := by
  let c i j := tensorEntry X (R i) (R j)
  let s := Finset.univ.filter fun i => Tetra (R i)
  let t := Finset.univ.filter fun i => ¬ Tetra (R i)
  have ht : (∑ i ∈ s, (R i).d) + (∑ i ∈ t, (R i).d) = Fintype.card G := by
    unfold s t
    rw [Finset.sum_filter_add_sum_filter_not]
    have e := hr 1
    simp only [Irrep.χ_one, ite_true] at e
    exact_mod_cast e
  have hs : (∑ i ∈ s, (R i).d) = ∑ i ∈ t, (R i).d := by
    have hp : 2 * (∑ i ∈ s, (R i).d) = Fintype.card G := by
      unfold s
      rw [Finset.sum_filter]
      exact heq
    omega
  have hsrow : (∑ i ∈ s, ∑ j ∈ t, c i j) = X.d * ∑ i ∈ s, (R i).d := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi' => ?_
    rw [← regular_tensor_row R hr X (R i)]
    unfold t
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj' : Tetra (R j)
    · have hi'' := (Finset.mem_filter.mp hi').2
      simp [hj', no_overlap X _ _ hx hi''.1 hj'.1]
    · simp [hj',c]
  have hcol : (∑ i ∈ s, ∑ j ∈ t, c i j) + (∑ i ∈ t, ∑ j ∈ t, c i j) =
      X.d * ∑ j ∈ t, (R j).d := by
    unfold s t
    rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => regular_tensor_column R hr X (R j)
  rw [hsrow,hs] at hcol
  have hz : (∑ i ∈ t, ∑ j ∈ t, c i j) = 0 := by omega
  have hai : i ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  have haj : j ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
  exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := c i) (fun _ _ => Nat.zero_le _) haj).trans
    ((Finset.single_le_sum (f := fun l => ∑ j ∈ t, c l j)
      (fun _ _ => Nat.zero_le _) hai).trans_eq hz))

include hr heq in
theorem sat_outside (X : Irrep G) (hx : Tetra X) (Y Z : Irrep G)
    (hy : ¬ Tetra Y) (hz : ¬ Tetra Z) : tensorEntry X Y Z = 0 := by
  have existsi (W : Irrep G) : ∃ i, (R i).χ = W.χ := by
    have h := regular_character_multiplicity R hr W
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (h.symm ▸ W.d_pos :
      0 < (Finset.univ.filter (fun i => (R i).χ = W.χ)).card)
    exact ⟨i,(Finset.mem_filter.mp hi).2⟩
  obtain ⟨i,hi⟩ := existsi Y
  obtain ⟨j,hj⟩ := existsi Z
  have he := sat_outside_idx R hr heq X hx i j (fun h => hy (Tetra.congr hi h))
    (fun h => hz (Tetra.congr hj h))
  apply Nat.cast_injective (R := ℂ)
  rw [← ip_tensor, ← hi, ← hj, ip_tensor, he]

end Saturated


variable {X τ : Irrep G} (hx : Tetra X)
  (hadj : ∀ g, adj X.χ g = 1 + τ.χ g)
  (hsat : ∀ Y Z : Irrep G, ¬Tetra Y → ¬Tetra Z → tensorEntry X Y Z = 0)

include hadj in
private lemma expand_tensor (Y Z : Irrep G) :
    ip (X.χ * Y.χ) (X.χ * Z.χ) = ip Y.χ Z.χ + ip (τ.χ * Y.χ) Z.χ := by
  unfold ip
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  have h : X.χ g * X.χ g⁻¹ = 1 + τ.χ g := hadj g
  simp only [Pi.mul_apply]
  calc
    _ = X.χ g * X.χ g⁻¹ * Y.χ g * Z.χ g⁻¹ := by ring
    _ = _ := by rw [h]; ring

include hx hadj hsat in
theorem rotation_closed (Y Z : Irrep G) (hy : Tetra Y) (hz : ¬Tetra Z) :
    tensorEntry τ Y Z = 0 := by
  have e := expand_tensor hadj Y Z
  have hi : Y.χ ≠ Z.χ := fun h => hz (Tetra.congr h hy)
  rw [ip_orth, ite_eq_right hi, zero_add, ip_tensor] at e
  apply Nat.cast_injective (R := ℂ)
  rw [← e, Nat.cast_zero]
  obtain ⟨κ,fκ,L,hl,_⟩ := tensor_list X Y
  rw [ip_decomp L _ hl]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [ip_symm, ip_tensor]
  have hn : ¬ Tetra (L i) := fun h =>
    entry_positive X Y L hl i (no_overlap _ _ _ hx hy.1 h.1)
  rw [hsat Z _ hz hn, Nat.cast_zero]

include hx hadj hsat in
lemma rotation_multiplicity_bound (hd : τ.d = 3) (Y σ : Irrep G)
    (hy : Tetra Y) (hσ : ∀ g, adj Y.χ g = 1 + σ.χ g) :
    2 ≤ tensorEntry τ τ σ := by
  have he (g : G) : τ.χ g⁻¹ = τ.χ g := by
    apply add_left_cancel (a := (1 : ℂ))
    rw [← hadj, ← hadj]
    simp [adj, mul_comm]
  have hnorm : ip (τ.χ * Y.χ) (τ.χ * Y.χ) = ((1 + tensorEntry τ τ σ : ℕ) : ℂ) := by
    rw [Nat.cast_add, Nat.cast_one, ← ip_tensor, ← ip_self τ]
    unfold ip
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    have e : Y.χ g⁻¹ * Y.χ g = 1 + σ.χ g⁻¹ := by simpa [adj] using hσ g⁻¹
    simp only [Pi.mul_apply, he]
    calc
      _ = (Y.χ g⁻¹ * Y.χ g) * τ.χ g * τ.χ g := by ring
      _ = _ := by rw [e]; ring
  obtain ⟨κ,fκ,L,hl,hdeg⟩ := tensor_list τ Y
  have htwo (i : κ) : (L i).d = 2 := by
    have hh : Tetra (L i) := by
      by_contra hn
      exact entry_positive τ Y L hl i (rotation_closed hx hadj hsat _ _ hy hn)
    exact hh.1
  simp_rw [htwo, hd, hy.1] at hdeg
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hdeg
  have hbound := norm_lower L hl _ hnorm
  omega

include hx hadj hsat in
/-- The degree-three traceless characters coincide in the saturated case. -/
theorem rotation_unique (hd : τ.d = 3) (Y σ : Irrep G)
    (hy : Tetra Y) (hdσ : σ.d = 3) (hσ : ∀ g, adj Y.χ g = 1 + σ.χ g) :
    τ.χ = σ.χ := by
  by_contra he
  have ha := rotation_multiplicity_bound hx hadj hsat hd X τ hx hadj
  have hb := rotation_multiplicity_bound hx hadj hsat hd Y σ hy hσ
  obtain ⟨κ,fκ,L,hl,hdeg⟩ := tensor_list τ τ
  have hcount (W : Irrep G) (hw : W.d = 3) :
      (∑ i, if (L i).χ = W.χ then (L i).d else 0) = tensorEntry τ τ W * 3 := by
    have hc := ip_count L hl W
    rw [ip_tensor, Nat.cast_inj, Finset.card_filter] at hc
    rw [hc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : (L i).χ = W.χ
    · simp [h, degree_eq h, hw]
    · simp [h]
  have hsum : (tensorEntry τ τ τ * 3 + tensorEntry τ τ σ * 3) ≤ τ.d * τ.d := by
    rw [← hdeg, ← hcount _ hd, ← hcount _ hdσ, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : (L i).χ = τ.χ
    · simp [h, he]
    · simp [h]; split <;> simp
  rw [hd] at hsum
  omega


include hx hadj hsat in
lemma tensor_shape (hd : τ.d = 3) (Y : Irrep G) (hy : Tetra Y) :
    ∃ A B : Irrep G, A.d = 1 ∧ B.d = 3 ∧ ∀ g, (X.χ * Y.χ) g = A.χ g + B.χ g := by
  obtain ⟨σ,hs,hσ⟩ := hy.2.1
  have e := rotation_unique hx hadj hsat hd Y σ hy hs hσ
  have hn : ip (X.χ * Y.χ) (X.χ * Y.χ) = ((2:ℕ) : ℂ) := by
    have hne : τ.χ ≠ (triv G).χ := by
      intro hh
      have ht := degree_eq hh
      rw [triv_degree,hd] at ht
      contradiction
    have hi : ip (τ.χ * Y.χ) Y.χ = ip τ.χ (triv G).χ + ip τ.χ τ.χ := by
      unfold ip
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun g _ => ?_
      have h : Y.χ g⁻¹ * Y.χ g = 1 + τ.χ g⁻¹ := by simpa [adj, e] using hσ g⁻¹
      rw [triv_char, Pi.mul_apply]
      calc
        _ = τ.χ g * (Y.χ g⁻¹ * Y.χ g) := by ring
        _ = _ := by rw [h]; ring
    rw [expand_tensor hadj Y Y, ip_self, hi, ip_self, ip_orth, ite_eq_right hne]
    norm_num
  obtain ⟨κ,fκ,L,hl,hdeg⟩ := tensor_list X Y
  rw [hx.1,hy.1] at hdeg
  have hk : Fintype.card κ = 2 := by
    apply le_antisymm (norm_lower L hl 2 hn)
    by_contra hh
    have : Subsingleton κ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hne : Nonempty κ := by
      by_contra! hempty
      simp at hdeg
    obtain ⟨k⟩ := hne
    have hm : (X.χ * Y.χ) = (L k).χ := by
      funext g
      rw [← hl, Finset.sum_eq_single k]
      · intro j _ hj
        exact (hj (Subsingleton.elim _ _)).elim
      · simp
    rw [hm, ip_self] at hn
    norm_num at hn
  obtain ⟨i,j,hij,huniv⟩ := Finset.card_eq_two.mp
    (show (Finset.univ : Finset κ).card = 2 by rw [Finset.card_univ,hk])
  have hmem : i ∉ ({j} : Finset κ) := by simp [hij]
  rw [huniv, Finset.sum_insert hmem, Finset.sum_singleton] at hdeg
  have hsum (g : G) : (X.χ * Y.χ) g = (L i).χ g + (L j).χ g := by
    rw [← hl, huniv, Finset.sum_insert hmem, Finset.sum_singleton]
  have hn2 : (L i).d ≠ 2 := fun h =>
    entry_positive X Y L hl i (no_overlap X Y (L i) hx hy.1 h)
  have hp := (L i).d_pos
  have hq := (L j).d_pos
  by_cases hh : (L i).d = 1
  · exact ⟨L i,L j,hh,by omega,hsum⟩
  · exact ⟨L j,L i,by omega,by omega,fun g => (hsum g).trans (add_comm _ _)⟩

lemma shape_entry {Y A B : Irrep G}
    (hs : ∀ g, (X.χ * Y.χ) g = A.χ g + B.χ g) (Z : Irrep G) :
    tensorEntry X Y Z = (if A.χ = Z.χ then 1 else 0) + (if B.χ = Z.χ then 1 else 0) := by
  apply Nat.cast_injective (R := ℂ)
  rw [← ip_tensor]
  calc
    _ = ip A.χ Z.χ + ip B.χ Z.χ := by
      unfold ip
      rw [← mul_add, ← Finset.sum_add_distrib]
      simp_rw [hs, add_mul]
    _ = _ := by simp [ip_orth]

lemma shape_entry_zero {Y A B : Irrep G}
    (ha : A.d = 1) (hb : B.d = 3)
    (hs : ∀ g, (X.χ * Y.χ) g = A.χ g + B.χ g) (Z : Irrep G)
    (h1 : Z.d ≠ 1) (h3 : Z.d ≠ 3) : tensorEntry X Y Z = 0 := by
  have hne1 : A.χ ≠ Z.χ := fun he => h1 ((degree_eq he).symm.trans ha)
  have hne3 : B.χ ≠ Z.χ := fun he => h3 ((degree_eq he).symm.trans hb)
  simp [shape_entry hs, hne1,hne3]

section Profiles
variable [DecidableEq G]
    (R : ι → Irrep G)
    (hr : ∀ g : G, (∑ i, (R i).χ g) =
       if g = 1 then (Fintype.card G : ℂ) else 0)
    (heq : 2 * (∑ i, if Tetra (R i) then (R i).d else 0) = Fintype.card G)

include hx hr heq in
theorem sat_degrees (Y : Irrep G) (hy : ¬ Tetra Y) :
    Y.d = 1 ∨ Y.d = 3 := by
  by_contra! h
  obtain ⟨τ,hd,hτ⟩ := hx.2.1
  have hout := sat_outside R hr heq X hx
  have hn : (∑ i, tensorEntry X (R i) Y) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : Tetra (R i)
    · obtain ⟨A,B,ha,hb,hs⟩ := tensor_shape hx hτ hout hd (R i) hi
      exact shape_entry_zero ha hb hs Y h.1 h.2
    · exact hout _ _ hi hy
  rw [regular_tensor_column R hr] at hn
  exact (Nat.mul_pos X.d_pos Y.d_pos).ne' hn

include hx hr heq in
theorem sat_linear_row (Y : Irrep G) :
    (∑ i, if (R i).d = 1 then tensorEntry X Y (R i) else 0) =
      if Tetra Y then 1 else 0 := by
  obtain ⟨τ,hd,hτ⟩ := hx.2.1
  have hout := sat_outside R hr heq X hx
  by_cases hy : Tetra Y
  · obtain ⟨A,B,ha,hb,hs⟩ := tensor_shape hx hτ hout hd Y hy
    rw [ite_eq_left hy]
    have hm := (regular_character_multiplicity R hr A).trans ha
    rw [Finset.card_filter] at hm
    refine Eq.trans ?_ hm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [shape_entry hs]
    by_cases e : (R i).χ = A.χ
    · have hne : B.χ ≠ (R i).χ := fun he => by
        have hf := degree_eq (he.trans e)
        omega
      simp [e.symm, hne, (degree_eq e).trans ha]
    · by_cases h1 : (R i).d = 1
      · have h3 : B.χ ≠ (R i).χ := fun he => by have hf := degree_eq he; omega
        simp [h1,h3,e,Ne.symm e]
      · simp [h1,e]
  · rw [ite_eq_right hy]
    refine Finset.sum_eq_zero fun i _ => ?_
    split
    · rename_i h1
      exact hout _ _ hy (fun h => by rw [h.1] at h1; contradiction)
    · rfl


include hx hr heq in
theorem sat_linear_count :
    8 * (∑ i, if (R i).d = 1 then (1:ℕ) else 0) = Fintype.card G := by
  have ht : (∑ i, if Tetra (R i) then (1:ℕ) else 0) =
      2 * (∑ i, if (R i).d = 1 then (1:ℕ) else 0) := by
    simp_rw [← sat_linear_row hx R hr heq]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : (R i).d = 1
    · simp only [ite_eq_left h]
      rw [regular_tensor_column R hr, hx.1, h]
    · simp [h]
  have he : (∑ i, if Tetra (R i) then (R i).d else 0) =
      2 * (∑ i, if Tetra (R i) then (1:ℕ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : Tetra (R i)
    · simp [h,h.1]
    · simp [h]
  rw [he,ht] at heq
  omega

include hx hr heq in
theorem sat_commutator : Nat.card (commutator G) = 8 := by
  have hl := regular_linear R hr 1 (commutator G).one_mem
  have hne : (Nat.card (commutator G) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [eq_div_iff hne] at hl
  let k := ∑ i, if (R i).d = 1 then (1:ℕ) else 0
  have hk : (k : ℂ) = ∑ i, if (R i).d = 1 then (R i).χ 1 else 0 := by
    unfold k
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hh : (R i).d = 1 <;> simp [hh]
  rw [← hk] at hl
  have hc : k * Nat.card (commutator G) = Fintype.card G := by exact_mod_cast hl
  have hs : 8*k = Fintype.card G := sat_linear_count hx R hr heq
  have hk0 : 0 < k := by have := Fintype.card_pos (α := G); omega
  exact Nat.eq_of_mul_eq_mul_left hk0 (hc.trans (by rw [← hs, mul_comm]))

include hx hr heq in
/-- The saturated profile, including the exact order of the commutator subgroup. -/
theorem saturated_profile :
    Nat.card (commutator G) = 8 ∧
    (∀ i, ¬ Tetra (R i) → (R i).d = 1 ∨ (R i).d = 3) ∧
    8 * (∑ i, if (R i).d = 3 then (R i).d else 0) = 3 * Fintype.card G := by
  have h := sat_degrees hx R hr heq
  refine ⟨sat_commutator hx R hr heq,fun i => h (R i), ?_⟩
  have ht : (∑ i, (R i).d) = Fintype.card G := by
    have e := hr 1
    simp only [Irrep.χ_one, ite_true] at e
    exact_mod_cast e
  have hsum : (∑ i, (R i).d) = (∑ i, if (R i).d = 1 then (1:ℕ) else 0) +
      (∑ i, if Tetra (R i) then (R i).d else 0) +
      (∑ i, if (R i).d = 3 then (R i).d else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hh : Tetra (R i)
    · simp [hh, hh.1]
    · rcases h _ hh with he | he <;> simp [hh, he]
  have hl := sat_linear_count hx R hr heq
  omega

end Profiles
end TotalProduct.TensorTest

