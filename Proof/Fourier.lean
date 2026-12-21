module

public import Proof.CentralTrace
public import Proof.Coset
public import Proof.Regular
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Exact Fourier inversion on the coset. Index the constituents of a regular
representation with repetitions. One copy has weight d/n, so a full class has d²/n. -/
open scoped Classical
noncomputable section
namespace TotalProduct
universe u
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]
variable {ι : Type} [Fintype ι]

def IsRegular (R : ι → Irrep G) : Prop :=
  ∀ g : G, (∑ i, (R i).χ g) = if g = 1 then (Fintype.card G : ℂ) else 0

def Irrep.bias (X : Irrep G) : ℂ :=
  ((∑ e : Ordering G, X.χ (outcome e)) / (X.d : ℂ)) / (Fintype.card G).factorial

theorem bias_coeff (X : Irrep G) {I : Type*} [Fintype I] [DecidableEq I]
    (b : Module.Basis I ℂ X.V) :
    X.bias = (Matrix.trace (groupPencil X.ρ b ^ Fintype.card G)).coeff (Polar.full G) /
      ((X.d : ℂ) * (Fintype.card G).factorial) := by
  rw [coeff_trace_character, Irrep.bias]
  simp [Irrep.χ, div_eq_mul_inv, mul_assoc, mul_comm]

theorem regular_linear (R : ι → Irrep G) (hr : IsRegular R)
    (g : G) (hg : g ∈ commutator G) :
    (∑ i, if (R i).d = 1 then (R i).χ g else 0) =
      (Fintype.card G : ℂ) / Nat.card (commutator G) := by
  have hh : (Nat.card (commutator G) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  apply (eq_div_iff hh).mpr
  rw [mul_comm, Finset.mul_sum]
  have aux (i : ι) : (Nat.card (commutator G) : ℂ) *
      (if (R i).d = 1 then (R i).χ g else 0) =
      ∑ k : commutator G, (R i).χ (g * (k : G)) := by
    rw [(R i).sum_commutator, mul_ite, mul_zero]
  simp_rw [aux]
  rw [Finset.sum_comm]
  simp_rw [show ∀ x : G, (∑ i, (R i).χ x) = _ from hr]
  let k0 : commutator G := ⟨g⁻¹, (commutator G).inv_mem hg⟩
  rw [Finset.sum_eq_single k0]
  · simp [k0]
  · intro k _ hk
    exact ite_eq_right (fun h => hk (Subtype.ext (eq_inv_of_mul_eq_one_right h)))
  · simp

theorem regular_nonlinear (R : ι → Irrep G) (hr : IsRegular R) (y : G) (hy : allowed y)
    (e : Ordering G) :
    (∑ i, if (R i).d = 1 then 0 else (R i).χ (outcome e * y⁻¹)) =
      (if outcome e = y then (Fintype.card G : ℂ) else 0)
        - (Fintype.card G : ℂ) / Nat.card (commutator G) := by
  let g := outcome e * y⁻¹
  have h : g ∈ commutator G := by
    rw [← Abelianization.ker_of, MonoidHom.mem_ker]
    dsimp [g]
    rw [map_mul, map_inv, mul_inv_eq_one]
    exact (show Abelianization.of (outcome e) = _ from outcome_allowed e).trans hy.symm
  apply eq_sub_of_add_eq
  rw [← regular_linear R hr g h, ← Finset.sum_add_distrib]
  calc
    _ = ∑ i, (R i).χ g := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hd : (R i).d = 1 <;> simp [hd,g]
    _ = _ := by rw [hr]; simp only [g, mul_inv_eq_one]

theorem fourier (R : ι → Irrep G) (hr : IsRegular R) (y : G) (hy : allowed y) :
    (Fintype.card G : ℂ) * ((prob y : ℂ) - (Nat.card (commutator G) : ℂ)⁻¹) =
      ∑ i, if (R i).d = 1 then 0 else (R i).bias * (R i).χ y⁻¹ := by
  have hs := congrArg (fun f : Ordering G → ℂ => ∑ e, f e)
    (funext (regular_nonlinear R hr y hy))

  rw [Finset.sum_comm, Finset.sum_sub_distrib] at hs
  have hcount : (∑ e : Ordering G, if outcome e = y then (Fintype.card G : ℂ) else 0)
      = (ways y : ℂ) * Fintype.card G := by
    rw [ways_sum, Nat.cast_sum, Finset.sum_mul]
    simp
  rw [hcount, Finset.sum_const, Finset.card_univ, orders_card, nsmul_eq_mul] at hs
  have hf : ((Fintype.card G).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  calc
    _ = ((ways y : ℂ) * Fintype.card G - (Fintype.card G).factorial *
        ((Fintype.card G : ℂ) / Nat.card (commutator G))) / (Fintype.card G).factorial := by
      simp only [prob, Complex.ofReal_div, Complex.ofReal_natCast]
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      have hc := mul_inv_cancel₀ hf
      linear_combination ((Fintype.card G : ℂ) * (Nat.card (commutator G) : ℂ)⁻¹) * hc
    _ = _ := by
      rw [← hs, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hd : (R i).d = 1
      · simp [hd]
      · simp only [ite_eq_right hd]
        simp only [Irrep.χ, Irrep.bias, Irrep.d, sum_character_outcome_mul]
        ring


/-- Contribution from one copy in the regular decomposition. -/
def cost (X : Irrep G) : ℝ := if X.d = 1 then 0 else ‖X.bias‖ * X.d

theorem point_fourier_bound (R : ι → Irrep G) (hr : IsRegular R) (y : G) (hy : allowed y) :
    (Fintype.card G : ℝ) * point y ≤ ∑ i, cost (R i) := by
  have he := congrArg (fun z : ℂ => ‖z‖) (fourier R hr y hy)
  rw [norm_mul, Complex.norm_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at he
  unfold point
  rw [he]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  unfold cost
  by_cases hd : (R i).d = 1
  · simp [hd]
  · rw [ite_eq_right hd, ite_eq_right hd, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_char_le (R i).ρ y⁻¹) (norm_nonneg _)

theorem D_fourier_bound (R : ι → Irrep G) (hr : IsRegular R) :
    (Fintype.card G : ℝ) * D G ≤ ∑ i, cost (R i) := by
  obtain ⟨y,hy,he⟩ := D_attained G
  rw [he]
  exact point_fourier_bound R hr y hy

theorem D_le_of_bias {b : ℝ} (hb : 0 ≤ b)
    (hyp : ∀ X : Irrep G, X.d ≠ 1 → ‖X.bias‖ ≤ b) : D G ≤ b := by
  obtain ⟨ι,inst,R,dim,hr⟩ := regular_decomp G
  have hn : 0 < (Fintype.card G : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hn
  refine (D_fourier_bound R hr).trans ?_
  calc
    _ ≤ ∑ i, (R i).d * b := by
      apply Finset.sum_le_sum
      intro i _
      unfold cost
      split
      · positivity
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hyp _ ‹_›) (by positivity)
    _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, dim]

end TotalProduct
