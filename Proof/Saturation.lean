module

public import Proof.Sharp
public import Proof.SmallMass
public import Proof.DerivedQuaternion

@[expose] public section

/-!
# Exact reduction at derived order eight

A tetrahedral constituent and |G'|=8 force saturation. All degree-two and
degree-three characters then have common restrictions in their respective
degrees. In particular there are just two signed moments to compute.
-/
noncomputable section
namespace TotalProduct.TensorTest
open Representation
open scoped Classical
universe u
variable {G : Type u} [Group G] [Fintype G] {X τ : Irrep G}
    {ι : Type} [Fintype ι]

private lemma adj_same_of_linear {Y A : Irrep G} (hx : Tetra X) (hd : A.d = 1)
    (hne : tensorEntry X Y A ≠ 0) (ht : τ.d = 3)
    (hχ : ∀ g, adj X.χ g = 1 + τ.χ g) :
    ∀ g, adj Y.χ g = 1 + τ.χ g := by
  have hy := tetra_of_linear hx hd hne
  obtain ⟨σ,hs,hσ⟩ := hy.2.1
  have he : τ.χ = σ.χ := by
    by_contra he
    obtain ⟨κ,fκ,L,hl,hdeg⟩ := tensor_list X Y
    obtain ⟨W,hw⟩ := extract_one L hl (by rw [self_product ht hχ hσ,ip_orth,ite_eq_right he,add_zero])
      (by rw [hdeg,hx.1,hy.1]; decide)
    have hW : W.χ = A.χ := by
      by_contra h
      apply hne
      apply Nat.cast_injective (R := ℂ)
      rw [← ip_tensor, ← hw, ip_orth, ite_eq_right h, Nat.cast_zero]
    have e := congrFun (hw.symm.trans hW) 1
    rw [Pi.mul_apply, X.χ_one, Y.χ_one, A.χ_one, hx.1, hy.1, hd] at e
    norm_num at e
  rw [he]
  exact hσ

section
variable [DecidableEq G]
variable (R : ι → Irrep G) (hr : IsRegular R)

include hr in
private lemma linear_row_le (hx : Tetra X) (Y : Irrep G) :
    (∑ i, if (R i).d = 1 then tensorEntry X Y (R i) else 0) ≤
    if Tetra Y then 1 else 0 := by
  by_cases hp : ∃ i, (R i).d = 1 ∧ tensorEntry X Y (R i) ≠ 0
  · obtain ⟨i,hi,hie⟩ := hp
    obtain ⟨τ,hd,hτ⟩ := hx.2.1
    have hy := tetra_of_linear hx hi hie
    have hy' := adj_same_of_linear hx hi hie hd hτ
    obtain ⟨A,B,ha,hb,hs⟩ := shape_same hx hy hd hτ hy'
    rw [ite_eq_left hy]
    have hm := (regular_character_multiplicity R hr A).trans ha
    rw [Finset.card_filter] at hm
    apply le_of_eq
    refine Eq.trans ?_ hm
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [shape_entry hs]
    by_cases e : (R j).χ = A.χ
    · have hne : B.χ ≠ (R j).χ := fun he => by
        have hf := degree_eq (he.trans e)
        omega
      simp [e.symm, hne, (degree_eq e).trans ha]
    · by_cases h1 : (R j).d = 1
      · have h3 : B.χ ≠ (R j).χ := fun he => by have hf := degree_eq he; omega
        simp [h1,h3,e,Ne.symm e]
      · simp [h1,e]
  · push Not at hp
    apply le_trans _ (Nat.zero_le _)
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro i _
    split
    · exact hp _ (by assumption)
    · rfl

include hr in
theorem weight_from_linear (hx : Tetra X) : 4 * linCount R ≤ tweight R := by
  have hle := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => linear_row_le R hr hx (R i))
  rw [Finset.sum_comm] at hle
  have hcol (i : ι) :
      (∑ j, if (R i).d = 1 then tensorEntry X (R j) (R i) else 0) =
      2 * (if (R i).d = 1 then 1 else 0) := by
    by_cases h : (R i).d = 1
    · simp only [ite_eq_left h]
      rw [regular_tensor_column R hr, hx.1, h]
    · simp [h]
  simp_rw [hcol] at hle
  rw [← Finset.mul_sum] at hle
  have htw : tweight R = 2 * (∑ i, if Tetra (R i) then (1:ℕ) else 0) := by
    unfold tweight
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : Tetra (R i)
    · simp [h,h.1]
    · simp [h]
  unfold linCount
  omega

include hr in
theorem linear_count :
    linCount R * Nat.card (commutator G) = Fintype.card G := by
  have hl := regular_linear R hr 1 (commutator G).one_mem
  have hne : (Nat.card (commutator G) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [eq_div_iff hne] at hl
  have hk : (linCount R : ℂ) = ∑ i, if (R i).d = 1 then (R i).χ 1 else 0 := by
    unfold linCount
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hh : (R i).d = 1 <;> simp [hh]
  rw [← hk] at hl
  exact_mod_cast hl

include hr in
theorem saturation_iff (hx : Tetra X) :
    2 * tweight R = Fintype.card G ↔ Nat.card (commutator G) = 8 := by
  refine ⟨sat_commutator hx R hr, fun hn => le_antisymm ?_ ?_⟩
  · exact regular_mass_le_half R hr X Tetra
      (fun Y Z hy hz => no_overlap X Y Z hx hy.1 hz.1)
  · have hl := linear_count R hr
    rw [hn] at hl
    have h := weight_from_linear R hr hx
    omega

end


theorem tetra_restriction (hx : Tetra X) (hn : Nat.card (commutator G) = 8)
    {c : commutator G} (hc : c ≠ 1) (hcc : c*c = 1) (h : commutator G) [DecidableEq G] :
    X.χ (h:G) = (if (h:G) = 1 then (2:ℂ) else 0) -
      (if (h:G) = (c:G) then (2:ℂ) else 0) := by
  obtain ⟨z,hz,hm,_,hsq⟩ := derived_squares hx hn
  have he : c = z := by
    by_contra h
    exact hz ((hsq c hc h).symm.trans hcc)
  subst z
  have hc' : (c:G) ≠ 1 := fun e => hc (Subtype.ext e)
  by_cases h1 : h = 1
  · subst h
    simp [Ne.symm hc', hx.1]
  by_cases h2 : h = c
  · subst h
    have hneg := (χ_negative X _ hm 1).1
    rw [mul_one, X.χ_one, hx.1] at hneg
    simp [hneg,hc']
  have hne1 : (h:G) ≠ 1 := fun e => h1 (Subtype.ext e)
  have hne2 : (h:G) ≠ (c:G) := fun e => h2 (Subtype.ext e)
  rw [six_zero hx hn hc hm h h1 h2,ite_eq_right hne1, ite_eq_right hne2, sub_zero]

omit [Fintype G] in
theorem linear_restriction (A : Irrep G) (ha : A.d = 1) (h : commutator G) :
    A.χ (h:G) = 1 := by
  rw [Irrep.χ,Representation.character,A.commutator_acts_trivially ha,
    LinearMap.trace_one,show Module.finrank ℂ A.V = 1 from ha,Nat.cast_one]

variable [DecidableEq G]

theorem rotation_restriction (hx : Tetra X) (hn : Nat.card (commutator G) = 8)
    {c : commutator G} (hc : c ≠ 1) (hcc : c*c = 1)
    (Z : Irrep G) (hz : Z.d = 3) (h : commutator G) :
    Z.χ (h:G) = (if (h:G) = 1 then (4:ℂ) else 0) +
      (if (h:G) = (c:G) then (4:ℂ) else 0) - 1 := by
  obtain ⟨ι, fi, R, _, hr⟩ := regular_decomp G
  have he := (saturation_iff R hr hx).mpr hn
  have hout := sat_outside R hr he X hx
  have hy : ∃ i, tensorEntry X (R i) Z ≠ 0 := by
    by_contra! haf
    have hb := regular_tensor_column R hr X Z
    simp [haf,hx.1,hz] at hb
  obtain ⟨i,hi⟩ := hy
  have hY : Tetra (R i) := by
    by_contra hne
    exact hi (hout _ _ hne (fun hh => by rw [hh.1] at hz; contradiction))
  obtain ⟨τ,hd,hτ⟩ := hx.2.1
  obtain ⟨A,B,ha,hb,hs⟩ := tensor_shape hx hτ hout hd (R i) hY
  have hbz : B.χ = Z.χ := by
    by_contra hne
    have haz : A.χ ≠ Z.χ := fun e => by have := degree_eq e; omega
    apply hi
    simp [shape_entry hs,hne,haz]
  have hq := hs (h:G)
  rw [hbz, Pi.mul_apply, linear_restriction A ha, tetra_restriction hx hn hc hcc,
    tetra_restriction hY hn hc hcc] at hq
  have hc' : (c:G) ≠ 1 := fun e => hc (Subtype.ext e)
  by_cases h1 : (h:G) = 1
  · rw [h1,Z.χ_one,hz]
    norm_num [Ne.symm hc']
  rw [ite_eq_right h1] at hq ⊢
  by_cases h2 : (h:G) = (c:G)
  · rw [ite_eq_left h2] at hq ⊢
    linear_combination -hq
  rw [ite_eq_right h2] at hq ⊢
  linear_combination -hq


private lemma sum_if_outcome (g : G) (a : ℂ) :
    (∑ e : Ordering G, if outcome e = g then a else 0) = (ways g : ℂ) * a := by
  rw [ways_sum, Nat.cast_sum, Finset.sum_mul]
  simp

variable (hn : Nat.card (commutator G) = 8) {c : commutator G} (hc : c ≠ 1) (hcc : c*c = 1)

include hn hc hcc in
theorem tetra_bias (hx : Tetra X) : X.bias = (signedTwo (c:G) : ℂ) := by
  have he (e : Ordering G) :
      X.χ (outcome e) = (if outcome e = 1 then (2:ℂ) else 0) -
        (if outcome e = c then 2 else 0) := by
    have h := (allowed_even (by rw [hn]; exact ⟨4,rfl⟩) _).mp (outcome_allowed e)
    exact tetra_restriction hx hn hc hcc ⟨_,h⟩
  rw [Irrep.bias,hx.1]
  simp_rw [he]
  rw [Finset.sum_sub_distrib, sum_if_outcome, sum_if_outcome, signedTwo, prob, prob]
  push_cast
  ring

include hn hc hcc in
theorem rotation_bias (hx : Tetra X) (Y : Irrep G) (hy : Y.d = 3) :
    Y.bias = (signedThree (c:G) : ℂ) := by
  have he (e : Ordering G) :
      Y.χ (outcome e) = (if outcome e = 1 then (4:ℂ) else 0) +
        (if outcome e = c then 4 else 0) - 1 := by
    have h := (allowed_even (by rw [hn]; exact ⟨4,rfl⟩) _).mp (outcome_allowed e)
    exact rotation_restriction hx hn hc hcc Y hy ⟨_,h⟩
  rw [Irrep.bias,hy]
  simp_rw [he]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_if_outcome, sum_if_outcome,
     Finset.sum_const, Finset.card_univ,orders_card,nsmul_eq_mul, signedThree, prob, prob]
  have hf : ((Fintype.card G).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  push_cast
  field_simp

include hn in
theorem rotation_bias_eq (hx : Tetra X) (Y Z : Irrep G)
    (hy : Y.d = 3) (hz : Z.d = 3) : Y.bias = Z.bias := by
  obtain ⟨k,hk,_,hkk,_⟩ := derived_squares hx hn
  rw [rotation_bias hn hk hkk hx Y hy, rotation_bias hn hk hkk hx Z hz]

include hn in
theorem tetra_bias_eq (hx : Tetra X) (Y : Irrep G) (hy : Tetra Y) :
    X.bias = Y.bias := by
  obtain ⟨k,hk,_,hkk,_⟩ := derived_squares hx hn
  rw [tetra_bias hn hk hkk hx, tetra_bias hn hk hkk hy]


include hn in
private theorem D_le_two_biases (hx : Tetra X) (ht : τ.d = 3) :
    D G ≤ ‖X.bias‖ / 2 + 3*‖τ.bias‖ / 8 := by
  obtain ⟨ι,fi,R,_,hr⟩ := regular_decomp G
  have he := (saturation_iff R hr hx).mpr hn
  obtain ⟨_,hdeg,hm⟩ := saturated_profile hx R hr he
  have h3 : (8:ℝ) * (∑ i, if (R i).d = 3 then ((R i).d:ℝ) else 0) =
      3 * Fintype.card G := by exact_mod_cast hm
  have h2 : (2:ℝ) * (∑ i, if Tetra (R i) then ((R i).d:ℝ) else 0) =
      Fintype.card G := by unfold tweight at he; exact_mod_cast he
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card G by positivity)
  apply (D_fourier_bound R hr).trans
  apply le_of_eq
  calc
    _ = (∑ i, if Tetra (R i) then ((R i).d:ℝ) else 0) * ‖X.bias‖ +
        (∑ i, if (R i).d = 3 then ((R i).d:ℝ) else 0) * ‖τ.bias‖ := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hy : Tetra (R i)
      · rw [cost,ite_eq_left hy, tetra_bias_eq hn hx _ hy]
        simp [hy.1,mul_comm]
      rw [ite_eq_right hy]
      rcases hdeg _ hy with hy'|hy'
      · simp [cost,hy']
      · rw [cost,rotation_bias_eq hn hx _ τ hy' ht]
        simp [hy', mul_comm]
    _ = _ := by linear_combination (‖X.bias‖/2) * h2 + (‖τ.bias‖/8) * h3

include hn in
/-- Exact two-moment formula without any trace estimate or orbit hypothesis. -/
theorem D_eq_two_biases (hx : Tetra X) (ht : τ.d = 3) :
    D G = ‖X.bias‖ / 2 + 3*‖τ.bias‖ / 8 := by
  refine le_antisymm (D_le_two_biases hn hx ht) ?_
  obtain ⟨k,hk,_,hkk,_⟩ := derived_squares hx hn
  rw [tetra_bias hn hk hkk hx, rotation_bias hn hk hkk hx τ ht,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      signedTwo, signedThree, ← two_points]
  have he : Even (Nat.card (commutator G)) := by rw [hn]; exact ⟨4,rfl⟩
  have h1 := point_le ((allowed_even he 1).mpr (commutator G).one_mem)
  have h2 := point_le ((allowed_even he (k:G)).mpr k.property)
  simpa only [point,hn,Nat.cast_ofNat] using max_le h1 h2

include hn hc hcc in
theorem D_eq_signed (hx : Tetra X) :
    D G = |signedTwo (c:G)| / 2 + 3 * |signedThree (c:G)| / 8 := by
  obtain ⟨Y,hy,_⟩ := hx.2.1
  rw [D_eq_two_biases hn hx hy, tetra_bias hn hc hcc hx, rotation_bias hn hc hcc hx Y hy,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]

end TotalProduct.TensorTest

