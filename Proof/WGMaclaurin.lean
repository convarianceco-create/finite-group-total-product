module

public import Proof.WGOverlap
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Maclaurin's inequality for nonnegative coordinates by finitely many
mean-preserving transfers. Applied to the actual matrix elements in Appendix C. -/
noncomputable section

namespace TotalProduct.Maclaurin

open Finset
variable {I : Type*} [DecidableEq I]

def elem (k : ℕ) (S : Finset I) (b : I → ℝ) : ℝ :=
  ∑ A ∈ S.powersetCard k, ∏ a ∈ A, b a

omit [DecidableEq I] in
lemma elem_agree (k : ℕ) (S : Finset I) {b c : I → ℝ} (h : ∀ i ∈ S, b i = c i) :
    elem k S b = elem k S c := by
  exact sum_congr rfl fun _ hA => prod_congr rfl fun i hi => h i ((mem_powersetCard.mp hA).1 hi)

lemma elem_insert (k : ℕ) (S : Finset I) (i : I) (hi : i ∉ S) (b : I → ℝ) :
    elem (k+1) (insert i S) b = elem (k+1) S b + b i * elem k S b := by
  have hn {A : Finset I} (hA : A ∈ S.powersetCard k) : i ∉ A :=
    fun h => hi ((mem_powersetCard.mp hA).1 h)
  unfold elem
  rw [powersetCard_succ_insert hi, sum_union, sum_image, mul_sum]
  · exact congrArg (_ + ·) (sum_congr rfl fun A hA => prod_insert (hn hA))
  · intro A hA B hB he
    simpa only [erase_insert (hn hA),erase_insert (hn hB)] using congrArg (fun a => a.erase i) he
  · rw [disjoint_left]
    intro A hA hB
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hB
    exact hi ((mem_powersetCard.mp hA).1 (mem_insert_self _ _))

lemma elem_two (k : ℕ) (S : Finset I) (i j : I) (hi : i ∉ S) (hj : j ∉ S)
    (hne : i ≠ j) (b : I → ℝ) :
    elem (k+2) (insert i (insert j S)) b = elem (k+2) S b +
      (b i+b j)*elem (k+1) S b + (b i*b j)*elem k S b := by
  rw [elem_insert (k+1) _ _ (by simp [hne,hi]),elem_insert (k+1) S _ hj,elem_insert k S _ hj]
  ring

/-- Move two coordinates toward the common mean. One new coordinate
becomes exactly the mean, preserving the sum. -/
theorem elem_bound (k : ℕ) (S : Finset I) (b : I → ℝ) (m : ℝ)
    (hb : ∀ i, 0 ≤ b i) (hs : ∑ i ∈ S, b i = (S.card:ℝ)*m) :
    elem k S b ≤ S.card.choose k * m^k := by
  by_cases good : ∀ i ∈ S, b i = m
  · rw [elem_agree k S (c:=fun _ => m) good]
    apply le_of_eq
    unfold elem
    simp only [prod_const]
    exact (sum_powersetCard k S (fun r => m^r)).trans (nsmul_eq_mul _ _)
  have eqs : ∑ i ∈ S, b i = ∑ _i ∈ S, m := hs.trans (by rw [sum_const,nsmul_eq_mul])
  have hi' : ∃ i ∈ S, b i < m := by
    by_contra! he
    exact good (fun i hi => ((sum_eq_sum_iff_of_le he).mp eqs.symm i hi).symm)
  have hj' : ∃ j ∈ S, m < b j := by
    by_contra! he
    exact good ((sum_eq_sum_iff_of_le he).mp eqs)
  obtain ⟨i,hi,li⟩ := hi'
  obtain ⟨j,hj,lj⟩ := hj'
  have hij : i ≠ j := fun he => by subst j; linarith
  let T := (S.erase i).erase j
  have hiT : i ∉ T := by simp [T]
  have hjT : j ∉ T := by simp [T]
  have eqS : S = insert i (insert j T) := by
    rw [show insert j T = S.erase i from insert_erase (mem_erase.mpr ⟨hij.symm,hj⟩), insert_erase hi]
  let c := fun x => if x=i then m else if x=j then b i+b j-m else b x
  have ci : c i = m := by simp [c]
  have cj : c j = b i+b j-m := by simp [c,hij.symm]
  have cT (a : I) (ha : a ∈ T) : c a = b a := by
    have ne1 : a ≠ i := fun he => hiT (he ▸ ha)
    have ne2 : a ≠ j := fun he => hjT (he ▸ ha)
    simp [c,ne1,ne2]
  have cp : ∀ i, 0 ≤ c i := by
    intro x
    unfold c
    split_ifs <;> linarith [hb i,hb x]
  have cs : ∑ a ∈ S, c a = (S.card:ℝ)*m := by
    rw [← hs,eqS,sum_insert (by simp [hij,hiT]),sum_insert hjT,
      sum_insert (by simp [hij,hiT]),sum_insert hjT,ci,cj,sum_congr rfl cT]
    ring
  have mono : elem k S b ≤ elem k S c := by
    match k with
    | 0 => simp [elem]
    | 1 => simp [elem,powersetCard_one,hs,cs]
    | r+2 =>
      have ht : 0 ≤ elem r T b := sum_nonneg fun _ _ => prod_nonneg fun _ _ => hb _
      have hc : b i*b j ≤ m*(b i+b j-m) := by nlinarith [mul_nonneg (sub_nonneg.mpr li.le) (sub_nonneg.mpr lj.le)]
      rw [eqS,elem_two _ T i j hiT hjT hij,elem_two _ T i j hiT hjT hij,
        elem_agree _ T cT,elem_agree _ T cT,elem_agree _ T cT,ci,cj]
      linarith [mul_le_mul_of_nonneg_right hc ht]
  have dec : (S.filter fun a => c a ≠ m).card < (S.filter fun a => b a ≠ m).card := by
    apply card_lt_card
    constructor
    · intro a ha
      obtain ⟨h₀,h₁⟩ := mem_filter.mp ha
      apply mem_filter.mpr
      refine ⟨h₀,?_⟩
      by_cases h : a=i
      · exact h ▸ li.ne
      by_cases h' : a=j
      · exact h' ▸ lj.ne'
      simpa [c,h,h'] using h₁
    · intro h
      exact (mem_filter.mp (h (mem_filter.mpr ⟨hi,li.ne⟩))).2 ci
  exact mono.trans (elem_bound k S c m cp cs)
termination_by (S.filter fun a => b a ≠ m).card
decreasing_by exact dec

theorem elem_complements (k : ℕ) (S : Finset I) (b : I → ℝ) (hk : k ≤ S.card) :
    (∑ A ∈ S.powersetCard k, ∏ a ∈ S \ A, b a) = elem (S.card-k) S b := by
  apply sum_bij (fun A _ => S \ A)
  · intro A hA
    obtain ⟨hA,e⟩ := mem_powersetCard.mp hA
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset hA,e]⟩
  · intro A hA B hB he
    have h := congrArg (fun s => S \ s) he
    simpa only [Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hA).1,
      Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hB).1] using h
  · intro A hA
    obtain ⟨hA,e⟩ := mem_powersetCard.mp hA
    exact ⟨S \ A,mem_powersetCard.mpr
      ⟨sdiff_subset,by rw [card_sdiff_of_subset hA,e,Nat.sub_sub_self hk]⟩,Finset.sdiff_sdiff_eq_self hA⟩
  · intros; rfl

end TotalProduct.Maclaurin

namespace TotalProduct.Irrep
open Finset Maclaurin

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (X : Irrep G)

/-- Appendix C, the elementary-symmetric mean inequality after any scalar-letter
removal. The remaining size m is Fᶜ.card. -/
theorem deleted_symmetric (u : X.V) (hu : u ≠ 0) (F : Finset G)
    (hf : ∀ g ∈ F, ∃ z : ℂ, X.ρ g = z • (1 : Module.End ℂ X.V))
    (r : ℕ) (hr : r ≤ Fᶜ.card) :
    (∑ J ∈ Fᶜ.powersetCard r, ∏ g ∈ Fᶜ \ J, ‖X.overlap u g‖ ^ 2) ≤
      Fᶜ.card.choose r * (((Fintype.card G:ℝ) / X.d - F.card) / Fᶜ.card) ^ (Fᶜ.card-r) := by
  rw [elem_complements r Fᶜ _ hr, ← Nat.choose_symm hr]
  apply elem_bound _ _ _ _ (fun _ => sq_nonneg _)
  rw [← X.remove_scalar u hu F hf]
  by_cases hz : Fᶜ.card = 0
  · rw [Finset.card_eq_zero.mp hz];simp
  exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hz)).symm

/-- Appendix C, the Cauchy step before estimating the squarefree coefficients
of the grouped polynomial. Coefficients at unavailable labels are unused. -/
theorem cauchy_minors (u : X.V) (hu : u ≠ 0) (F : Finset G)
    (hf : ∀ g ∈ F, ∃ z : ℂ, X.ρ g = z • (1 : Module.End ℂ X.V))
    (r : ℕ) (hr : r ≤ Fᶜ.card) (p : Finset G → ℂ) :
    ‖∑ J ∈ Fᶜ.powersetCard r, p J * ∏ g ∈ Fᶜ \ J, X.overlap u g‖ ^ 2 ≤
      (∑ J ∈ Fᶜ.powersetCard r, ‖p J‖ ^ 2) *
       (Fᶜ.card.choose r * (((Fintype.card G:ℝ) / X.d - F.card) / Fᶜ.card) ^ (Fᶜ.card-r)) := by
  let S := Fᶜ.powersetCard r
  have hn := norm_sum_le S (fun J => p J * ∏ g ∈ Fᶜ \ J, X.overlap u g)
  simp only [norm_mul,norm_prod] at hn
  apply (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
  apply (sum_mul_sq_le_sq_mul_sq S (fun J => ‖p J‖)
    (fun J => ∏ g ∈ Fᶜ \ J, ‖X.overlap u g‖)).trans
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg (fun _ _ => sq_nonneg _))
  simp only [← Finset.prod_pow]
  exact X.deleted_symmetric u hu F hf r hr

end TotalProduct.Irrep
end
