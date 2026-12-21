module

public import Proof.TensorEquality
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Quaternion rigidity in the saturated case

For an irreducible X passing the tensor test with commutator subgroup H of
order eight, the restriction to H is faithful with character 2,-2,0,...,0.
The group H is isomorphic to Q8. We give an explicit generator construction.
-/
noncomputable section
namespace TotalProduct.TensorTest
open Representation
open scoped Classical
universe u
variable {G : Type u} [Group G] {X : Irrep G}

private lemma mat_sq (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M*M + M.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) = M.trace • M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

private lemma mat_det_one (M : G →* Matrix (Fin 2) (Fin 2) ℂ) (h : commutator G) :
    (M (h:G)).det = 1 := by
  let f := Matrix.detMonoidHom.comp M
  have hh : commutator G ≤ f.ker := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x,y,rfl⟩
    change f (x*y*x⁻¹*y⁻¹) = 1
    rw [map_mul, map_mul, map_mul, mul_comm (f x) (f y), mul_assoc (f y),
      ← map_mul, mul_inv_cancel, map_one, mul_one, ← map_mul, mul_inv_cancel, map_one]
  exact hh h.property

lemma derived_CH (hx : X.d = 2) (h : commutator G) :
    X.ρ (h:G) * X.ρ (h:G) + 1 = X.χ (h:G) • X.ρ (h:G) := by
  let e := Module.finBasisOfFinrankEq ℂ X.V hx
  let F := LinearMap.toMatrixAlgEquiv e
  let M := F.toMonoidHom.comp X.ρ
  have hd : (F (X.ρ (h:G))).det = 1 := mat_det_one M h
  have tr : X.χ (h:G) = (F (X.ρ (h:G))).trace := LinearMap.trace_eq_matrix_trace ℂ e _
  apply F.injective
  rw [tr, map_add, map_one, map_mul, map_smul, ← mat_sq, hd, one_smul]

lemma derived_trace (hx : X.d = 2) (h : commutator G) :
    X.χ ((h:G) * (h:G)) = X.χ (h:G) ^ 2 - 2 ∧ X.χ ((h:G)⁻¹) = X.χ (h:G) := by
  have hd : X.χ 1 = 2 := by simp [hx]
  have e := derived_CH hx h
  have hl := congrArg (LinearMap.trace ℂ X.V) e
  rw [map_add, map_smul, smul_eq_mul, ← map_mul, ← map_one X.ρ] at hl
  change X.χ ((h:G)*(h:G)) + X.χ 1 = X.χ (h:G) * X.χ (h:G) at hl
  rw [hd] at hl
  refine ⟨by rw [pow_two]; exact eq_sub_of_add_eq hl,?_⟩
  have he := congrArg (· * X.ρ ((h:G)⁻¹)) e
  rw [add_mul, mul_assoc, one_mul, smul_mul_assoc, ← map_mul, mul_inv_cancel,
    map_one, mul_one] at he
  have hh := congrArg (LinearMap.trace ℂ X.V) he
  rw [map_add, map_smul, smul_eq_mul, ← map_one X.ρ] at hh
  change X.χ (h:G) + X.χ ((h:G)⁻¹) = X.χ (h:G) * X.χ 1 at hh
  rw [hd] at hh
  linear_combination hh

lemma derived_values (hx : X.d = 2) (hn : Nat.card (commutator G) = 8)
    (h : commutator G) :
    adj X.χ (h:G) = 4 ∨ adj X.χ (h:G) = 2 ∨ adj X.χ (h:G) = 0 := by
  have hd : X.χ 1 = 2 := by simp [hx]
  have h8 : (h:G) ^ 8 = 1 := by
    have he : h^8=1 := hn ▸ pow_card_eq_one'
    exact congrArg (fun z : commutator G => (z:G)) he
  have hpow (i : ℕ) : X.χ ((h:G)^(2*i)) = X.χ ((h:G)^i)^2 - 2 := by
    rw [Nat.mul_comm, pow_mul, pow_two]
    exact (derived_trace hx (h^i)).1
  have h4 := hpow 4
  rw [show 2*4=8 by rfl, h8, hd] at h4
  have hf : X.χ ((h:G)^4)^2 = (2:ℂ)^2 := by linear_combination -h4
  have h2 := hpow 2
  have h1 := hpow 1
  rw [show 2*2=4 by rfl] at h2
  rw [show 2*1=2 by rfl, pow_one] at h1
  rw [adj, (derived_trace hx h).2, ← pow_two]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hf with e|e
  · have hh : X.χ ((h:G)^2)^2 = (2:ℂ)^2 := by linear_combination e - h2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with k|k
    · left; linear_combination k - h1
    · right; right; linear_combination k - h1
  · have hh : X.χ ((h:G)^2)^2 = 0 := by linear_combination e - h2
    have h0 := eq_zero_of_pow_eq_zero hh
    right; left; linear_combination h0 - h1


lemma exists_negative (hx : Tetra X) :
    ∃ c : commutator G, c ≠ 1 ∧ X.ρ (c:G) = -1 := by
  obtain ⟨a,b,ha,hb,hc⟩ := hx.2.2
  have hneg : X.ρ (a*b*a⁻¹*b⁻¹) = -1 := by
    apply comm_negative X hx.1 a b <;> simp [adj,ha,hb,hc]
  have hmem : a*b*a⁻¹*b⁻¹ ∈ commutator G := by
    rw [commutator_eq_closure]
    exact Subgroup.subset_closure ⟨a,b,rfl⟩
  refine ⟨⟨_,hmem⟩,?_,hneg⟩
  intro h
  have he := congrArg (fun z : commutator G => (z:G)) h
  change a*b*a⁻¹*b⁻¹ = 1 at he
  rw [he,map_one] at hneg
  have ht := congrArg (LinearMap.trace ℂ X.V) hneg
  simp only [map_neg, LinearMap.trace_one,show Module.finrank ℂ X.V = 2 from hx.1] at ht
  norm_num at ht

variable [Fintype G]

lemma six_zero (hx : Tetra X) (hn : Nat.card (commutator G) = 8)
    {c : commutator G} (hc : c ≠ 1) (hm : X.ρ (c:G) = -1)
    (h : commutator G) (h1 : h ≠ 1) (hz : h ≠ c) : X.χ (h:G) = 0 := by
  obtain ⟨τ,ht,hτ⟩ := hx.2.1
  have hadd : ∑ k : commutator G, adj X.χ (k:G) = 8 := by
    have hi := τ.sum_commutator 1
    simp only [one_mul, ht, show (3:ℕ) ≠ 1 by decide, ite_false] at hi
    simp_rw [hτ]
    rw [Finset.sum_add_distrib, hi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, hn]
    norm_num
  have ht1 : X.χ 1 = 2 := by simp [hx.1]
  have h1' : adj X.χ ((1 : commutator G):G) = 4 := by
    change adj X.χ 1 = _
    rw [adj, inv_one, ht1]
    norm_num
  have hm' : adj X.χ (c:G) = 4 := by
    have hv := (χ_negative X _ hm 1).1
    rw [mul_one, ht1] at hv
    rw [adj, (derived_trace hx.1 c).2, hv]
    norm_num
  let f (k : commutator G) := (adj X.χ (k:G)).re
  have hfn (k : commutator G) : 0 ≤ f k := by
    unfold f
    rcases derived_values hx.1 hn k with e | e | e <;> rw [e] <;> norm_num
  have hf : ∑ k, f k = 8 := by
    unfold f
    rw [← Complex.re_sum, hadd]
    norm_num
  have hf1 : f 1 = 4 := by unfold f; rw [h1']; norm_num
  have hfc : f c = 4 := by unfold f; rw [hm']; norm_num
  have hsum := Finset.sum_le_univ_sum_of_nonneg
    (s := ({h,c,1} : Finset (commutator G))) hfn
  rw [hf, Finset.sum_insert (by simp [h1,hz]), Finset.sum_insert (by simp [hc]),
    Finset.sum_singleton, hf1, hfc] at hsum
  apply χ_zero_of_adj_zero X hx.1
  unfold f at hsum
  rcases derived_values hx.1 hn h with hh|hh|hh
  · rw [hh] at hsum; norm_num at hsum
  · rw [hh] at hsum; norm_num at hsum
  · exact hh

lemma derived_faithful (hx : Tetra X) (hn : Nat.card (commutator G) = 8) :
    Function.Injective (X.ρ.comp (commutator G).subtype) := by
  obtain ⟨c,hc,hm⟩ := exists_negative hx
  rw [← MonoidHom.ker_eq_bot_iff]
  apply bot_unique
  intro h hmem
  have hr : X.ρ (h:G) = 1 := hmem
  have ht : X.χ (h:G) = 2 := by
    rw [Irrep.χ, Representation.character, hr, LinearMap.trace_one,
      show Module.finrank ℂ X.V = 2 from hx.1]; norm_num
  change h = 1
  by_contra h1
  have hz : h ≠ c := by
    intro hh
    have he := (χ_negative X _ hm 1).1
    rw [hh] at ht
    simp [ht,hx.1] at he
    norm_num at he
  rw [six_zero hx hn hc hm h h1 hz] at ht
  norm_num at ht

theorem derived_squares (hx : Tetra X) (hn : Nat.card (commutator G) = 8) :
    ∃ c : commutator G, c ≠ 1 ∧ X.ρ (c:G) = -1 ∧ c*c = 1 ∧
      ∀ h : commutator G, h ≠ 1 → h ≠ c → h*h = c := by
  obtain ⟨c,hc,hm⟩ := exists_negative hx
  have hi := derived_faithful hx hn
  refine ⟨c,hc,hm,?_,?_⟩
  · apply hi
    change X.ρ ((c:G)*(c:G)) = X.ρ 1
    rw [map_mul,hm,map_one,neg_mul_neg, one_mul]
  intro h h1 hz
  have he := derived_CH hx.1 h
  rw [six_zero hx hn hc hm h h1 hz,zero_smul] at he
  apply hi
  change X.ρ ((h:G)*(h:G)) = X.ρ (c:G)
  rw [map_mul,hm]
  exact eq_neg_of_add_eq_zero_left he


section Presentation
open QuaternionGroup
variable {H : Type*} [Group H]

private lemma qeight_criterion (hn : Nat.card H = 8) (r s : H) (hr : r*r ≠ 1)
    (hrr : r*r*(r*r) = 1) (hss : s*s = r*r) (hrs : r*s = s*r⁻¹) :
    Nonempty (H ≃* QuaternionGroup 2) := by
  let A (i : ZMod (2 * 2)) := r ^ i.val
  have h0 : A 0 = 1 := by simp [A]
  have h2 : A 2 = r*r := by change r ^ 2 = _; rw [pow_two]
  have h4 : r^(2*2) = 1 := by rw [pow_mul,pow_two,pow_two]; exact hrr
  have ha (i j : ZMod (2*2)) : A (i+j) = A i * A j := by
    unfold A
    rw [ZMod.val_add, ← pow_eq_pow_mod _ h4, pow_add]
  have hb (i : ZMod (2*2)) : A (-i) = (A i)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← ha, add_neg_cancel,h0]
  have hc (i : ZMod (2*2)) : A i * s = s * A (-i) := by
    rw [hb]
    change r^i.val * s = s * (r^i.val)⁻¹
    have hs (n : ℕ) : r^n * s = s * (r^n)⁻¹ := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, mul_assoc,hrs,← mul_assoc,ih,mul_inv_rev, ← inv_pow]
        rw [mul_assoc, ← pow_succ, ← pow_succ']
    exact hs _
  let f : QuaternionGroup 2 →* H := {
    toFun := fun x => match x with
      | a i => A i
      | xa i => s * A i
    map_one' := h0
    map_mul' := by
      rintro (i | i) (j | j)
      · exact ha i j
      · change s * A (j-i) = A i * (s * A j)
        rw [sub_eq_add_neg,add_comm,ha,← mul_assoc,← mul_assoc,hc]
      · change s * A (i+j) = s * A i * A j
        rw [ha,mul_assoc]
      · change A ((↑(2:ℕ) : ZMod (2*2))+j-i) = s * A i * (s * A j)
        rw [sub_eq_add_neg, add_assoc, add_comm j, ha, ha]
        change A 2 * (A (-i) * A j) = _
        rw [h2, ← hss, mul_assoc s (A i), ← mul_assoc (A i), hc]
        simp only [mul_assoc] }
  have hf2 : f (a 2) ≠ 1 := fun h => hr (h2.symm.trans h)
  have hinj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff]
    apply bot_unique
    intro x hx
    have hx' : f x = 1 := hx
    have hcases : ∀ x : QuaternionGroup 2, x = 1 ∨ x = a 2 ∨ x*x = a 2 := by decide +kernel
    rcases hcases x with h|h|h
    · exact h
    · exact (hf2 (h ▸ hx')).elim
    · exact (hf2 (by rw [← h,map_mul,hx',one_mul])).elim
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [hn]; decide)
  have hbije : Function.Bijective f := by
    rw [Nat.bijective_iff_injective_and_card]
    exact ⟨hinj,by rw [Nat.card_eq_fintype_card, QuaternionGroup.card, hn]⟩
  exact ⟨(MulEquiv.ofBijective f hbije).symm⟩

theorem q8_of_squares (hn : Nat.card H = 8) (c : H) (hc : c ≠ 1)
    (hcc : c*c = 1) (hsq : ∀ h : H, h ≠ 1 → h ≠ c → h*h = c) :
    Nonempty (H ≃* QuaternionGroup 2) := by
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [hn]; decide)
  let _ := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card] at hn
  obtain ⟨r,_,hr⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({(1:H),c} : Finset H).card < Finset.univ.card by
      rw [Finset.card_univ,hn]
      have he := Finset.card_insert_le (1:H) {c}
      rw [Finset.card_singleton] at he
      omega)
  obtain ⟨s,_,hs⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({r,r⁻¹,(1:H),c} : Finset H).card < Finset.univ.card by
      rw [Finset.card_univ,hn]
      have h1 := Finset.card_insert_le (1:H) {c}
      have h2 := Finset.card_insert_le r⁻¹ {(1:H),c}
      have h3 := Finset.card_insert_le r {r⁻¹,(1:H),c}
      rw [Finset.card_singleton] at h1
      omega)
  simp [not_or] at hr hs
  have hrr := hsq r hr.1 hr.2
  have hss := hsq s hs.2.2.1 hs.2.2.2
  have hr1 : r*s ≠ 1 := fun he => hs.2.1 (eq_inv_of_mul_eq_one_right he)
  have hrc : r*s ≠ c := fun he => hs.1 (mul_left_cancel (he.trans hrr.symm))
  have hrs : r*s*r = s := by
    apply mul_right_cancel (b := s)
    rw [mul_assoc (r*s), hsq _ hr1 hrc, hss]
  rw [← Nat.card_eq_fintype_card] at hn
  exact qeight_criterion hn r s (hrr ▸ hc) (by rw [hrr,hcc]) (hss.trans hrr.symm)
    (eq_mul_inv_of_mul_eq hrs)

end Presentation

theorem derived_quaternion (hx : Tetra X) (hn : Nat.card (commutator G) = 8) :
    Nonempty (commutator G ≃* QuaternionGroup 2) := by
  obtain ⟨c,hc,_,hcc,hall⟩ := derived_squares hx hn
  exact q8_of_squares hn c hc hcc hall


end TotalProduct.TensorTest

