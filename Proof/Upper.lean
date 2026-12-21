module

public import Proof.Fourier
public import Proof.TensorExclusion
public import Proof.Sharp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
/-! Scaling and the global mass inequality for honest irreducible coefficients.
The hypotheses in the reductions below are not numerical conclusions of this file. -/
open scoped Classical
noncomputable section
namespace TotalProduct
open TensorTest
universe u

def scale (n : ℕ) : ℝ := (3:ℝ) ^ ((3 * n : ℝ) / 8)
theorem scale_pos (n : ℕ) : 0 < scale n := Real.rpow_pos_of_pos (by norm_num) _
theorem scale_pow (n : ℕ) : scale n ^ 8 = (3:ℝ) ^ (3*n) := by
  unfold scale
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 3),
      ← Real.rpow_natCast]
  congr 1
  push_cast
  ring

variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]

def score (G : Type u) [Group G] [Fintype G] [DecidableEq G] :=
  scale (Fintype.card G) * D G
def load (X : Irrep G) : ℝ := scale (Fintype.card G) * ‖X.bias‖

theorem upper_iff : Upper G ↔ score G ≤ Cstar := by
  unfold Upper score
  rw [← scale_pow, ← mul_pow]
  exact pow_le_pow_iff_left₀ (mul_nonneg (scale_pos _).le (D_nonneg _)) Cstar_pos.le (by decide)

theorem tight_iff : Tight G ↔ score G = Cstar := by
  have h : 0 ≤ score G := mul_nonneg (scale_pos _).le (D_nonneg G)
  unfold Tight
  rw [← scale_pow, ← mul_pow]
  exact ⟨fun he => le_antisymm
    ((pow_le_pow_iff_left₀ h Cstar_pos.le (by decide : 8 ≠ 0)).mp he.le)
    ((pow_le_pow_iff_left₀ Cstar_pos.le h (by decide : 8 ≠ 0)).mp he.ge),
    fun he => congrArg (· ^ (8:ℕ)) he⟩

theorem Cstar_floor : (202194:ℝ)/100000 < Cstar := by
  have hd : 0 < (FiniteChecks.den : ℝ) := by exact_mod_cast FiniteChecks.gap.1
  unfold Cstar
  rw [div_lt_div_iff₀ (by norm_num) hd, mul_comm _ (100000:ℝ)]
  exact_mod_cast FiniteChecks.gap.2.1

theorem score_le_of_load {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ X : Irrep G, X.d ≠ 1 → load X ≤ c) : score G ≤ c := by
  unfold score
  rw [mul_comm, ← le_div_iff₀ (scale_pos _)]
  refine D_le_of_bias (div_nonneg hc (scale_pos _).le) ?_
  intro X hx
  rw [le_div_iff₀ (scale_pos _), mul_comm]
  exact h _ hx

theorem strict_of_load (h : ∀ X : Irrep G, X.d ≠ 1 → load X ≤ 2005 / 1000) :
    Upper G ∧ ¬Tight G := by
  have hs : score G < Cstar :=
    lt_of_le_of_lt (score_le_of_load (by norm_num) h)
      (lt_trans (by norm_num) Cstar_floor)
  exact ⟨upper_iff.mpr hs.le, fun he => hs.ne (tight_iff.mp he)⟩

variable {ι : Type} [Fintype ι]

def mass (R : ι → Irrep G) (P : Irrep G → Prop) : ℕ :=
  ∑ i, if P (R i) then (R i).d else 0

/-- Per-representation estimates with three explicit budgets. -/
structure Envelope (G : Type u) [Group G] [Fintype G] [DecidableEq G] (a b l : ℝ) : Prop where
  tetra : ∀ X : Irrep G, Tetra X → load X ≤ 2*a
  other : ∀ X : Irrep G, X.d = 2 → ¬ Tetra X → load X ≤ b
  high : ∀ X : Irrep G, 3 ≤ X.d → load X ≤ l

theorem weighted (R : ι → Irrep G) (hr : IsRegular R)
    (hd : ∑ i, (R i).d = Fintype.card G)
    {a b l : ℝ} (E : Envelope G a b l) (hl : 0 ≤ l) :
    Fintype.card G * score G ≤
       (mass R Tetra : ℝ) * (2*a-b) +
       (mass R (fun X => X.d = 2) : ℝ) * (b-l) + (Fintype.card G : ℝ) * l := by
  let s := scale (Fintype.card G)
  have hX (X : Irrep G) : s * cost X ≤
      (if Tetra X then (X.d : ℝ) else 0) * (2*a-b) +
      (if X.d = 2 then (X.d : ℝ) else 0) * (b-l) + X.d * l := by
    have hpos : 0 ≤ (X.d : ℝ) := by positivity
    by_cases ht : Tetra X
    · have he := mul_le_mul_of_nonneg_right (E.tetra X ht) hpos
      rw [cost, ite_eq_right (show X.d ≠ 1 by rw [ht.1]; decide),
        ite_eq_left ht, ite_eq_left ht.1]
      change s * ‖X.bias‖ * _ ≤ _ at he
      linarith
    rw [ite_eq_right ht, cost]
    by_cases h1 : X.d = 1
    · rw [ite_eq_left h1, h1]
      simp [hl]
    rw [ite_eq_right h1]
    by_cases h2 : X.d = 2
    · have he := mul_le_mul_of_nonneg_right (E.other X h2 ht) hpos
      rw [ite_eq_left h2]
      change s * ‖X.bias‖ * _ ≤ _ at he
      linarith
    · have hg : 3 ≤ X.d := by have := X.d_pos; omega
      have he := mul_le_mul_of_nonneg_right (E.high X hg) hpos
      rw [ite_eq_right h2]
      change s * ‖X.bias‖ * _ ≤ _ at he
      linarith
  calc
    _ = s * (Fintype.card G * D G) := by unfold score s; ring
    _ ≤ s * (∑ i, cost (R i)) := mul_le_mul_of_nonneg_left (D_fourier_bound R hr) (scale_pos _).le
    _ ≤ _ := by
      rw [Finset.mul_sum]
      have he : (Fintype.card G : ℝ) * l = ∑ i, ((R i).d : ℝ) * l := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, hd]
      rw [he]
      simp only [mass, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => hX (R i)

end TotalProduct
