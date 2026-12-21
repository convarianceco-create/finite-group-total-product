module

public import Proof.TensorEquality
public import Mathlib.Tactic.IntervalCases

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
/-!
# Small orders and the last possible unsaturated tensor masses

Two inequivalent adjoints force a degree-four constituent and two
degree-three classes. Otherwise the number of tetrahedral classes is
exactly the number of linear characters.
-/
noncomputable section
namespace TotalProduct.TensorTest
open Representation
open scoped Classical
universe u
variable {G : Type u} [Group G] [Fintype G]
    {ι : Type} [Fintype ι]

lemma extract_one {f : G → ℂ} (L : ι → Irrep G)
    (hl : ∀ g, ∑ i, (L i).χ g = f g)
    (hn : ip f f = 1) (hne : 0 < ∑ i, (L i).d) :
    ∃ W : Irrep G, W.χ = f := by
  have hle : Fintype.card ι ≤ 1 := norm_lower L hl 1 (by simpa using hn)
  have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hle
  have hne' : Nonempty ι := by
    by_contra! hempty
    simp at hne
  obtain ⟨i⟩ := hne'
  refine ⟨L i,funext (fun g => ?_)⟩
  rw [← hl, Finset.sum_eq_single i]
  · intro j _ hj
    exact (hj (Subsingleton.elim _ _)).elim
  · simp

lemma self_product {X Y τ σ : Irrep G} (ht : τ.d = 3)
    (hx : ∀ g, adj X.χ g = 1 + τ.χ g) (hy : ∀ g, adj Y.χ g = 1 + σ.χ g) :
    ip (X.χ * Y.χ) (X.χ * Y.χ) = 1 + ip τ.χ σ.χ := by
  have hne : τ.χ ≠ (triv G).χ := by
    intro hh
    have e := degree_eq hh
    rw [triv_degree,ht] at e
    contradiction
  have hi : ip (τ.χ * Y.χ) Y.χ = ip τ.χ (triv G).χ + ip τ.χ σ.χ := by
    unfold ip
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    have h : Y.χ g⁻¹ * Y.χ g = 1 + σ.χ g⁻¹ := by simpa [adj] using hy g⁻¹
    rw [triv_char, Pi.mul_apply]
    calc
      _ = τ.χ g * (Y.χ g⁻¹ * Y.χ g) := by ring
      _ = _ := by rw [h]; ring
  have hsplit : ip (X.χ * Y.χ) (X.χ * Y.χ) = ip Y.χ Y.χ + ip (τ.χ * Y.χ) Y.χ := by
    unfold ip
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Pi.mul_apply]
    calc
      _ = adj X.χ g * Y.χ g * Y.χ g⁻¹ := by unfold adj; ring
      _ = _ := by rw [hx]; ring
  rw [hsplit,ip_self,hi,ip_orth,ite_eq_right hne,zero_add]

omit [Fintype G] in
private lemma one_dim_adj (A : Irrep G) (hd : A.d = 1) (g : G) : adj A.χ g = 1 := by
  obtain ⟨z,hz,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hd (A.ρ g)
  have e : A.χ g = z := by
    rw [Irrep.χ,Representation.character,hz,map_smul,LinearMap.trace_id,
      show Module.finrank ℂ A.V = 1 from hd]
    simp
  have hh : A.ρ g * A.ρ g⁻¹ = A.ρ 1 := by rw [← map_mul,mul_inv_cancel]
  rw [hz, smul_mul_assoc, show (LinearMap.id : Module.End ℂ A.V) = 1 from rfl,
    one_mul] at hh
  have h := congrArg (LinearMap.trace ℂ A.V) hh
  rw [map_smul, smul_eq_mul] at h
  change z * A.χ g⁻¹ = A.χ 1 at h
  rw [adj,e,h,A.χ_one,hd,Nat.cast_one]

/-- A linear constituent of X ⊗ Y forces Y to pass the same tensor test. -/
theorem tetra_of_linear {X Y A : Irrep G} (hx : Tetra X) (hd : A.d = 1)
    (hne : tensorEntry X Y A ≠ 0) : Tetra Y := by
  have hi : ip (X.ρ.dual.tprod A.ρ).character Y.χ ≠ 0 := by
    rw [show ip (X.ρ.dual.tprod A.ρ).character Y.χ = (tensorEntry X Y A : ℂ) from ?_]
    · exact Nat.cast_ne_zero.mpr hne
    rw [← ip_tensor]
    unfold ip
    congr 1
    refine Fintype.sum_equiv (Equiv.inv G) _ _ ?_
    intro g
    simp [Irrep.χ, mul_assoc, mul_comm, mul_left_comm]
  let σ := X.ρ.dual.tprod A.ρ
  have hs (g:G) : σ.character g = X.χ g⁻¹ * A.χ g := by
    simp [σ,Irrep.χ]
  have ha (g:G) : adj σ.character g = adj X.χ g := by
    rw [adj,hs,hs,inv_inv]
    calc
      _ = adj X.χ g * adj A.χ g := by unfold adj; ring
      _ = _ := by rw [one_dim_adj A hd,mul_one]
  have hn : ip σ.character σ.character = 1 := by
    rw [← ip_self X]
    unfold ip
    congr 1
    exact Finset.sum_congr rfl fun g _ => ha g
  have hf : Module.finrank ℂ (TensorProduct ℂ (Module.Dual ℂ X.V) A.V) = 2 := by
    have e := hs 1
    rw [Representation.char_one, inv_one, X.χ_one, A.χ_one, hx.1, hd] at e
    rw [Nat.cast_one, mul_one, Nat.cast_inj] at e
    exact e
  have : Nontrivial (TensorProduct ℂ (Module.Dual ℂ X.V) A.V) :=
    Module.finrank_pos_iff.mp (hf.symm ▸ (by decide : 0 < 2))
  obtain ⟨κ,fκ,L,hl⟩ := char_decomp 2 _ hf σ
  obtain ⟨k,hk⟩ := find_constituent L hl Y hi
  have : Subsingleton κ := Fintype.card_le_one_iff_subsingleton.mp
    (norm_lower L hl 1 (by simpa using hn))
  have e : Y.χ = σ.character := by
    funext g
    rw [← hl,Finset.sum_eq_single k]
    · rw [hk]
    · intro j _ ne; exact (ne (Subsingleton.elim _ _)).elim
    · simp
  have hde := congrFun e 1
  rw [Irrep.χ_one,Representation.char_one,hf,Nat.cast_inj] at hde
  obtain ⟨a,b,ha',hb,hc⟩ := hx.2.2
  obtain ⟨τ,ht,hτ⟩ := hx.2.1
  refine ⟨hde, ⟨τ,ht,fun g => by rw [e,ha,hτ]⟩, a,b,?_,?_,?_⟩ <;>
    apply χ_zero_of_adj_zero Y hde <;> rw [e,ha] <;> simp [adj,ha',hb,hc]


lemma shape_same {X Y τ : Irrep G} (hx : Tetra X) (hy : Tetra Y)
    (ht : τ.d = 3) (hx' : ∀ g, adj X.χ g = 1 + τ.χ g)
    (hy' : ∀ g, adj Y.χ g = 1 + τ.χ g) :
    ∃ A B : Irrep G, A.d = 1 ∧ B.d = 3 ∧ ∀ g, (X.χ * Y.χ) g = A.χ g + B.χ g := by
  have hn : ip (X.χ * Y.χ) (X.χ * Y.χ) = ((2:ℕ) : ℂ) := by
    rw [self_product ht hx' hy',ip_self]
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


variable [DecidableEq G] (R : ι → Irrep G) (hr : IsRegular R)
abbrev tweight (R : ι → Irrep G) : ℕ := ∑ i, if Tetra (R i) then (R i).d else 0
abbrev linCount (R : ι → Irrep G) : ℕ := ∑ i, if (R i).d = 1 then 1 else 0

include hr in
lemma reg_order : (∑ i, (R i).d) = Fintype.card G := by
  have e := hr 1
  simp only [Irrep.χ_one, ite_true] at e
  exact_mod_cast e

include hr in
lemma class_order (X : Irrep G) :
    (∑ i, if (R i).χ = X.χ then (R i).d else 0) = X.d^2 := by
  have he := regular_character_multiplicity R hr X
  rw [Finset.card_filter] at he
  rw [pow_two, ← he, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : (R i).χ = X.χ
  · simp [h,degree_eq h,he]
  · simp [h]

include hr in
lemma large_if_distinct {X Y τ σ : Irrep G} (hx : Tetra X) (hy : Tetra Y)
    (ht : τ.d = 3) (hs : σ.d = 3)
    (hx' : ∀ g, adj X.χ g = 1 + τ.χ g)
    (hy' : ∀ g, adj Y.χ g = 1 + σ.χ g)
    (hne : τ.χ ≠ σ.χ) :
    tweight R + 34 ≤ Fintype.card G := by
  obtain ⟨κ,fκ,L,hl,hdeg⟩ := tensor_list X Y
  obtain ⟨W,hw⟩ := extract_one L hl (by rw [self_product ht hx' hy',ip_orth,ite_eq_right hne,add_zero])
    (by rw [hdeg,hx.1,hy.1]; decide)
  have hw4 : W.d = 4 := by
    have he := congrFun hw 1
    rw [Pi.mul_apply, W.χ_one, X.χ_one,Y.χ_one,hx.1,hy.1] at he
    have hh : W.d = 2 * 2 := by exact_mod_cast he
    exact hh
  have hu : (∑ i, if Tetra (R i) then (R i).d else 0) + τ.d^2 + σ.d^2 + W.d^2 ≤
      ∑ i, (R i).d := by
    rw [← class_order R hr τ, ← class_order R hr σ, ← class_order R hr W,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : Tetra (R i)
    · have h2 := h.1
      have nt : (R i).χ ≠ τ.χ := fun h => by have := degree_eq h; omega
      have ns : (R i).χ ≠ σ.χ := fun h => by have := degree_eq h; omega
      have nw : (R i).χ ≠ W.χ := fun h => by have := degree_eq h; omega
      simp [h,nt,ns,nw]
    rw [ite_eq_right h, zero_add]
    by_cases w : (R i).χ = W.χ
    · have h4 := degree_eq w
      have nt : (R i).χ ≠ τ.χ := fun h => by have := degree_eq h; omega
      have ns : (R i).χ ≠ σ.χ := fun h => by have := degree_eq h; omega
      rw [ite_eq_right nt, ite_eq_right ns, ite_eq_left w]; simp
    rw [ite_eq_right w,add_zero]
    by_cases he : (R i).χ = τ.χ
    · simp [he,hne]
    · simp [he]; split <;> simp
  rw [ht,hs,hw4,reg_order R hr] at hu
  unfold tweight
  omega


include hr in
private lemma small_linear_row {X : Irrep G} (hx : Tetra X)
    (hsmall : Fintype.card G < tweight R + 34) (Y : Irrep G) :
    (∑ i, if (R i).d = 1 then tensorEntry X Y (R i) else 0) =
      if Tetra Y then 1 else 0 := by
  obtain ⟨τ,hd,hτ⟩ := hx.2.1
  by_cases hy : Tetra Y
  · obtain ⟨σ,hs',hσ⟩ := hy.2.1
    have he : τ.χ = σ.χ := by
      by_contra e
      exact hsmall.not_ge (large_if_distinct R hr hx hy hd hs' hτ hσ e)
    obtain ⟨A,B,ha,hb,hs⟩ := shape_same hx hy hd hτ (fun g => by rw [hσ,he])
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
      by_contra hne
      exact hy (tetra_of_linear hx h1 hne)
    · rfl

include hr in
theorem small_linear {X : Irrep G} (hx : Tetra X)
    (hsmall : Fintype.card G < tweight R + 34) : tweight R = 4 * linCount R := by
  have ht : (∑ i, if Tetra (R i) then (1:ℕ) else 0) = 2 * linCount R := by
    simp_rw [← small_linear_row R hr hx hsmall]
    unfold linCount
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : (R i).d = 1
    · simp only [ite_eq_left h]
      rw [regular_tensor_column R hr, hx.1, h]
    · simp [h]
  have h : tweight R = 2 * (∑ i, if Tetra (R i) then (1:ℕ) else 0) := by
    unfold tweight
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : Tetra (R i)
    · simp [h,h.1]
    · simp [h]
  omega

private abbrev unitsOf (R : ι → Irrep G) (m : ℕ) :=
  ∑ i, if (R i).d = m then (R i).d else 0

include hr in
private lemma small_degrees (hn : Fintype.card G ≤ 48) :
    linCount R + unitsOf R 2 + unitsOf R 3 + unitsOf R 4 + unitsOf R 5 + unitsOf R 6 =
    Fintype.card G := by
  unfold unitsOf linCount
  rw [← reg_order R hr, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hl : (R i).d^2 ≤ Fintype.card G := by
    rw [← class_order R hr, ← reg_order R hr]
    refine Finset.sum_le_sum fun j _ => ?_
    split <;> simp
  have hhi : (R i).d ≤ 6 := by
    by_contra! hh
    have he := Nat.pow_le_pow_left (show 7 ≤ (R i).d from hh) 2
    omega
  have hlo := (R i).d_pos
  interval_cases (R i).d <;> simp

include hr in
private lemma small_test {X : Irrep G} (hx : Tetra X)
    (hn : Fintype.card G = 24 ∨ Fintype.card G = 48)
    (hsmall : Fintype.card G < tweight R + 34) :
    2 * tweight R = Fintype.card G ∨ tweight R ≤ 12 ∧ Fintype.card G = 48 := by
  have hl : tweight R = 4 * linCount R := small_linear R hr hx hsmall
  have htot := small_degrees R hr (by omega)
  have htwo : tweight R ≤ unitsOf R 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : Tetra (R i)
    · rw [ite_eq_left hi, ite_eq_left hi.1]
    · rw [ite_eq_right hi]; exact Nat.zero_le _
  have hhalf : 2 * unitsOf R 2 ≤ Fintype.card G := degree_two_le_half R hr X hx
  obtain ⟨τ,hτ,_⟩ := hx.2.1
  have hthree : 9 ≤ unitsOf R 3 := by
    rw [show 9 = τ.d^2 by rw [hτ]; decide, ← class_order R hr]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : (R i).χ = τ.χ
    · rw [ite_eq_left h, ite_eq_left ((degree_eq h).trans hτ)]
    · rw [ite_eq_right h]; exact Nat.zero_le _
  have h2 : 4 ∣ unitsOf R 2 := regular_degree_mass_dvd R hr 2
  have h3 : 9 ∣ unitsOf R 3 := regular_degree_mass_dvd R hr 3
  have h4 : 16 ∣ unitsOf R 4 := regular_degree_mass_dvd R hr 4
  have h5 : 25 ∣ unitsOf R 5 := regular_degree_mass_dvd R hr 5
  have h6 : 36 ∣ unitsOf R 6 := regular_degree_mass_dvd R hr 6
  have hlpos : 0 < linCount R := by
    have h : (triv G).d^2 ≤ linCount R := by
      rw [← class_order R hr]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : (R i).χ = (triv G).χ
      · rw [ite_eq_left h, (degree_eq h).trans triv_degree, ite_eq_left rfl]
      · rw [ite_eq_right h]; exact Nat.zero_le _
    rw [triv_degree] at h
    omega
  have hlo : unitsOf R 3 = 9 ∨ unitsOf R 3 = 18 ∨ unitsOf R 3 = 27 := by omega
  have he5 : unitsOf R 5 = 0 ∧ unitsOf R 6 = 0 := by omega
  rcases hlo with h|h|h <;> omega

include hr in
theorem mass24 {X : Irrep G} (hx : Tetra X) (hn : Fintype.card G = 24) :
    2 * tweight R = Fintype.card G := by
  have he := small_test R hr hx (Or.inl hn) (by omega)
  omega

include hr in
theorem mass48 {X : Irrep G} (hx : Tetra X) (hn : Fintype.card G = 48)
    (hne : 2 * tweight R ≠ Fintype.card G) :
    tweight R ≤ 12 := by
  have h : 4 ∣ tweight R := tetra_weight_dvd R hr
  by_cases hh : Fintype.card G < tweight R + 34
  · exact ((small_test R hr hx (Or.inr hn) hh).resolve_left hne).1
  omega


end TotalProduct.TensorTest

