module

public import Proof.Comparison

@[expose] public section

/-!
# Explicit exception handling away from the tetrahedral case

Only the per-irreducible load estimates are hypotheses. The multiplicities of
degrees, including the forced four linear summands at order 20 with a degree
four, follow from the actual character decomposition.
-/
open scoped Classical
noncomputable section
namespace TotalProduct
open TensorTest

universe u
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]

structure OrdinaryEstimates (G : Type u) [Group G] [Fintype G] [DecidableEq G] : Prop where
  regular : ∀ X : Irrep G, ¬ Tetra X → X.d ≠ 1 →
    (Fintype.card G = 20 → X.d ≠ 4) → Fintype.card G ≠ 36 → load X ≤ 2005/1000
  twenty : Fintype.card G = 20 → ∀ X : Irrep G, X.d = 4 → load X ≤ 2234/1000
  thirtysix3 : Fintype.card G = 36 → ∀ X : Irrep G, X.d = 3 → load X ≤ 2118/1000
  thirtysixOther : Fintype.card G = 36 → ∀ X : Irrep G,
    ¬ Tetra X → X.d ≠ 1 → X.d ≠ 3 → load X ≤ 1710/1000

namespace OrdinaryEstimates
variable {ι : Type} [Fintype ι]

def weight (R : ι → Irrep G) (m : ℕ) : ℕ :=
  ∑ i, if (R i).d = m then (R i).d else 0

theorem weight_lower (R : ι → Irrep G) (hr : IsRegular R) (X : Irrep G) :
    X.d ^ 2 ≤ weight R X.d := by
  apply Nat.le_of_dvd _ (regular_degree_mass_dvd R hr X.d)
  have hp : 0 < (Finset.univ.filter (fun i => (R i).χ = X.χ)).card := by
    rw [regular_character_multiplicity R hr X]
    exact X.d_pos
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
  have hd := degree_eq (Finset.mem_filter.mp hi).2
  apply Finset.sum_pos'
  · intro j _; exact Nat.zero_le _
  exact ⟨i,Finset.mem_univ _,by rw [ite_eq_left hd]; exact (R i).d_pos⟩

theorem one_weight (R : ι → Irrep G) (hr : IsRegular R) : 1 ≤ weight R 1 := by
  simpa using weight_lower R hr (triv G)

omit [DecidableEq G] in
theorem weight_pair (R : ι → Irrep G) (hd : ∑ i, (R i).d = Fintype.card G)
    (m : ℕ) (hm : m ≠ 1) :
    weight R 1 + weight R m ≤ Fintype.card G := by
  rw [← hd,weight,weight,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> omega

omit [DecidableEq G] in
theorem weight_three (R : ι → Irrep G) (hd : ∑ i, (R i).d = Fintype.card G)
    (m : ℕ) (hm : m ≠ 1) (hn : m ≠ 4) :
    weight R 1 + weight R 4 + weight R m ≤ Fintype.card G := by
  rw [← hd,weight,weight,weight,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> omega

theorem order20_degrees (R : ι → Irrep G) (hr : IsRegular R)
    (hd : ∑ i, (R i).d = Fintype.card G)
    (hn : Fintype.card G = 20) (X : Irrep G) (hx : X.d = 4)
    (Y : Irrep G) (hy : Y.d ≠ 1) : Y.d = 4 := by
  by_contra hne
  have hX := weight_lower R hr X
  rw [hx] at hX
  have hY := weight_lower R hr Y
  have h4 : 4 ≤ Y.d^2 :=
    Nat.pow_le_pow_left (show 2 ≤ Y.d by have := Y.d_pos; omega) 2
  have h1 := one_weight R hr
  have hs := weight_three R hd Y.d hy hne
  omega

/-- A weighted bound retaining both the linear mass and one special degree. -/
theorem budget (R : ι → Irrep G) (hr : IsRegular R)
    (hd : ∑ i, (R i).d = Fintype.card G)
    (m : ℕ) (hm : m ≠ 1) (a b : ℝ)
    (hb : ∀ X : Irrep G, X.d = m → load X ≤ b)
    (ha : ∀ X : Irrep G, X.d ≠ 1 → X.d ≠ m → load X ≤ a) :
    Fintype.card G * score G ≤
      ((Fintype.card G : ℝ) - weight R 1) * a + weight R m * (b-a) := by
  calc
    _ = scale (Fintype.card G) * (Fintype.card G * D G) := by unfold score; ring
    _ ≤ scale (Fintype.card G) * (∑ i, cost (R i)) :=
      mul_le_mul_of_nonneg_left (D_fourier_bound R hr) (scale_pos _).le
    _ ≤ _ := by
      have h : (Fintype.card G : ℝ) = ∑ i, ((R i).d : ℝ) := by exact_mod_cast hd.symm
      rw [Finset.mul_sum]
      conv => rhs; rw [h]
      simp only [weight,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,
        ← Finset.sum_sub_distrib,Finset.sum_mul,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      by_cases h1 : (R i).d = 1
      · simp [cost,h1,Ne.symm hm]
      rw [cost,ite_eq_right h1,ite_eq_right h1,← mul_assoc]
      have hnn : (0:ℝ) ≤ (R i).d := by positivity
      by_cases he : (R i).d = m
      · rw [ite_eq_left he]
        have hh := mul_le_mul_of_nonneg_right (hb _ he) hnn
        unfold load at hh
        linarith
      rw [ite_eq_right he]
      have hh := mul_le_mul_of_nonneg_right (ha _ h1 he) hnn
      unfold load at hh
      linarith

end OrdinaryEstimates

open OrdinaryEstimates

theorem ordinary_strict (h : OrdinaryEstimates G) (hn : ¬∃ X : Irrep G, Tetra X) :
    score G < 2021551/1000000 := by
  obtain ⟨ι,inst,R,hd,hr⟩ := regular_decomp G
  have h1 := one_weight R hr
  have ht (X : Irrep G) : ¬ Tetra X := fun t => hn ⟨X,t⟩
  by_cases h36 : Fintype.card G = 36
  · have hv : 3^2 ∣ weight R 3 := regular_degree_mass_dvd R hr 3
    have hs := weight_pair R hd 3 (by decide)
    have h3 : weight R 3 ≤ 27 := by omega
    have hh := budget R hr hd 3 (by decide) (1710/1000) (2118/1000)
      (h.thirtysix3 h36) (fun X => h.thirtysixOther h36 X (ht X))
    have l : (1:ℝ) ≤ weight R 1 := by exact_mod_cast h1
    have u : (weight R 3:ℝ) ≤ 27 := by exact_mod_cast h3
    rw [h36,Nat.cast_ofNat] at hh
    linarith
  by_cases h4 : Fintype.card G = 20 ∧ ∃ X : Irrep G, X.d = 4
  · obtain ⟨h20,X,hX⟩ := h4
    have hv : 4^2 ∣ weight R 4 := regular_degree_mass_dvd R hr 4
    have hs := weight_pair R hd 4 (by decide)
    have upper : weight R 4 ≤ 16 := by omega
    have hh := budget R hr hd 4 (by decide) 0 (2234/1000) (h.twenty h20)
      (fun Y hy hy4 => False.elim (hy4 (order20_degrees R hr hd h20 X hX Y hy)))
    have u : (weight R 4:ℝ) ≤ 16 := by exact_mod_cast upper
    rw [h20,Nat.cast_ofNat] at hh
    linarith
  have hu : score G ≤ 2005/1000 := score_le_of_load (by norm_num)
    (fun X hx => h.regular X (ht X) hx (fun n d => h4 ⟨n,X,d⟩) h36)
  linarith

end TotalProduct
