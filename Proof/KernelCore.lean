module

public import Proof.Size
public import Proof.SpinCertified
public import Proof.RotCompute
public import Proof.Saturation

@[expose] public section

/-!
Kernel bridge. The two integer checks are explicit propositions about terminating
functions. The native evaluation files are deliberately absent from this import graph.
-/
open scoped Classical
noncomputable section
namespace TotalProduct
open TP144 TensorTest
universe u
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]

theorem scale_144 : scale 144 = (3:ℝ)^54 := by
  unfold scale
  rw [show (3*(144:ℕ):ℝ)/8 = ((54:ℕ):ℝ) by norm_num, Real.rpow_natCast]

theorem kernel_score (c t : Bool) :
    score (W c t) = (3:ℝ)^54 *
      (|((Four.answer 12 : ℤ) : ℝ) / ((2:ℝ)^144 * (2 * Nat.factorial 144))| / 2 +
      3 * |((Rot.answer3 : ℤ) : ℝ) / (3 * Nat.factorial 144)| / 8) := by
  have h₂ : signedTwo (centralZ c t) =
      (Four.answer 12 : ℝ) / ((2:ℝ)^144 * (2 * Nat.factorial 144)) := by
    apply Complex.ofReal_inj.mp
    rw [signed_two_coeff, Qu.reduction, Qu.raw_eq, Qu.trace_lucas]
    simp only [Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_ofNat, Four.answer_eq]
    rw [mul_div_mul_left _ _ (by norm_num : (2:ℂ)^144 ≠ 0)]
    rfl
  have h₃ : signedThree (centralZ c t) = (Rot.answer3 : ℝ) / (3 * Nat.factorial 144) := by
    apply Complex.ofReal_inj.mp
    rw [Rot.signed_three_answer]
    push_cast
    rfl
  rw [score,card,scale_144,witness_D,h₂,h₃]

theorem candidates_maximize (s : SpinIntegerCheck) (r : RotIntegerCheck)
    (h : Candidate G) : score G = Cstar ∧
      ∀ y : G, allowed y → (point y = D G ↔ y = 1) := by
  have e2 := spin_of_check s
  have e3 := rot_of_check r
  refine ⟨tight_iff.mp (candidate_tight e2 e3 h), ?_⟩
  obtain ⟨c,t,⟨e⟩⟩ := h
  intro y hy
  have he := unique_if_evaluated e2 e3 c t (e y) ((allowed_iso e y).mpr hy)
  rw [point_iso, ← D_iso e, map_eq_one_iff e e.injective] at he
  exact he

theorem full_conditional (h : Estimates G) (s : SpinIntegerCheck) (r : RotIntegerCheck) :
    Upper G ∧ (Tight G ↔ Candidate G) ∧
    (Fintype.card G ≠ 144 → score G < 2021551/1000000) :=
  sharp_reduction h (sizeFacts G) (spin_of_check s) (rot_of_check r)

/-- No numerical checks are needed to exclude other groups, conditional on
the stated per-representation estimates. -/
theorem exclude_other (h : Estimates G) (hne : ¬ Candidate G) :
    score G < Cstar ∧ (Fintype.card G ≠ 144 → score G < 2021551/1000000) :=
  exclusion h (sizeFacts G) hne

theorem small_rotation (X : Irrep G) (hx : Tetra X)
    (h : Nat.card (commutator G) = 8)
    (he : ∃ Y : Irrep G, Y.d = 3 ∧ load Y ≤ thirdCap (Fintype.card G)) :
    ∀ Y : Irrep G, Y.d = 3 → load Y ≤ thirdCap (Fintype.card G) := by
  obtain ⟨Z,hz,hb⟩ := he
  intro Y hy
  unfold load at *
  rw [rotation_bias_eq h hx Y Z hy hz]
  exact hb

end TotalProduct
