module

public import Proof.Upper
public import Proof.TensorEquality

@[expose] public section

/-! Comparison outside saturation. Bounds in the premise are on normalized
irreducible traces. The regular family, tensor inequality and rounding of
its masses are proved, not input assumptions. -/
open scoped Classical
noncomputable section
namespace TotalProduct
open TensorTest
universe u
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]
variable {ι : Type} [Fintype ι]
abbrev twos (R : ι → Irrep G) := mass R (fun X => X.d = 2)
abbrev tetraMass (R : ι → Irrep G) := mass R Tetra

theorem mass_order (R : ι → Irrep G) (hr : IsRegular R) (X : Irrep G) (hx : Tetra X) :
    tetraMass R ≤ twos R ∧ 2 * twos R ≤ Fintype.card G ∧ 4 ∣ tetraMass R := by
  have he : twos R = ∑ i, if (R i).d = 2 then (R i).d else 0 := by
    unfold twos mass
    exact Finset.sum_congr rfl fun i _ => by by_cases hh : (R i).d = 2 <;> simp [hh]
  rw [he]
  refine ⟨Finset.sum_le_sum ?_, degree_two_le_half R hr X hx, tetra_weight_dvd R hr⟩
  intro i _
  by_cases hi : Tetra (R i)
  · rw [ite_eq_left hi, ite_eq_left hi.1]
  · rw [ite_eq_right hi]; exact Nat.zero_le _

theorem scaled_half (R : ι → Irrep G) (hr : IsRegular R)
    (hd : ∑ i, (R i).d = Fintype.card G)
    (X : Irrep G) (hx : Tetra X)
    {a b l : ℝ} (E : Envelope G a b l) (hl : 0 ≤ l) (hlb : l ≤ b) :
    (Fintype.card G : ℝ) * score G ≤
      Fintype.card G * a -
      ((Fintype.card G:ℝ)/2 - tetraMass R) * (2*a-b) + Fintype.card G * l / 2 := by
  have ht : (2:ℝ) * (twos R:ℝ) ≤ Fintype.card G := by
    exact_mod_cast (mass_order R hr X hx).2.1
  have h := weighted R hr hd E hl
  change (Fintype.card G:ℝ) * score G ≤
    (tetraMass R:ℝ) * (2*a-b) + (twos R:ℝ) * (b-l) + Fintype.card G * l at h
  linarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hlb)]

/-- For orders divisible by 24 the mass gap is at least four full units,
not merely one unit. -/
theorem strict_of_gap (R : ι → Irrep G) (hr : IsRegular R)
    (hd : ∑ i, (R i).d = Fintype.card G)
    (X : Irrep G) (hx : Tetra X)
    (hn : 24 ∣ Fintype.card G) (hgap : 2 * tetraMass R ≠ Fintype.card G)
    {a b l : ℝ} (E : Envelope G a b l) (hl : 0 ≤ l)
    (hlb : l ≤ b) (hba : b ≤ 2*a)
    (hsave : (Fintype.card G:ℝ) * l / 2 < 4 * (2*a-b)) :
    score G < a := by
  obtain ⟨hle,ht,hdiv⟩ := mass_order R hr X hx
  have hnat : 8 + 2 * tetraMass R ≤ Fintype.card G := by
    obtain ⟨r,hr'⟩ := hdiv
    obtain ⟨k,hk⟩ := hn
    omega
  have hreal : (8:ℝ) + 2 * (tetraMass R:ℝ) ≤ Fintype.card G := by exact_mod_cast hnat
  have h := scaled_half R hr hd X hx E hl hlb
  have hmul := mul_le_mul_of_nonneg_right (show (4:ℝ) ≤
    (Fintype.card G:ℝ)/2 - tetraMass R by linarith) (sub_nonneg.mpr hba)
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (Fintype.card G) : (0:ℝ) ≤ _)
  linarith

/-- The effective inputs of Appendix A, in the unsaturated large-order branch. -/
theorem large_gap (R : ι → Irrep G) (hr : IsRegular R)
    (hd : ∑ i, (R i).d = Fintype.card G)
    (X : Irrep G) (hx : Tetra X) (hn : 24 ∣ Fintype.card G)
    (hn72 : 72 ≤ Fintype.card G)
    (hgap : 2 * tetraMass R ≠ Fintype.card G)
    {a : ℝ} (ha : 9/5 ≤ a) (E : Envelope G a 2 (9/(2*Fintype.card G))) :
    score G < a := by
  have hp : (72:ℝ) ≤ Fintype.card G := by exact_mod_cast hn72
  have h2 : 0 < (Fintype.card G:ℝ) := by positivity
  refine strict_of_gap R hr hd X hx hn hgap E (by positivity)
    ((div_le_iff₀ (by positivity)).mpr (by linarith)) (by linarith) ?_
  rw [show (Fintype.card G:ℝ) * (9/(2*Fintype.card G)) = 9/2 by field_simp]
  linarith

/-- At large orders, non-strictness forces exact saturation of the tensor bound. -/
theorem force_saturation (R : ι → Irrep G) (hr : IsRegular R)
    (hd : ∑ i, (R i).d = Fintype.card G)
    (X : Irrep G) (hx : Tetra X) (hn : 24 ∣ Fintype.card G) (hn72 : 72 ≤ Fintype.card G)
    {a : ℝ} (ha : 9/5 ≤ a) (ha' : a ≤ Cstar) (E : Envelope G a 2 (9/(2*Fintype.card G)))
    (h : Cstar ≤ score G) : 2 * tetraMass R = Fintype.card G := by
  by_contra he
  exact (large_gap R hr hd X hx hn hn72 he ha E).not_ge (ha'.trans h)


/-- In the saturated branch the exact remaining mass is 3/8. -/
theorem bound_saturated (R : ι → Irrep G) (hr : IsRegular R)
    (X : Irrep G) (hx : Tetra X) (hs : 2 * tetraMass R = Fintype.card G)
    {a w : ℝ} (ha : ∀ Y : Irrep G, Tetra Y → load Y ≤ 2*a)
    (hw : ∀ Y : Irrep G, Y.d = 3 → load Y ≤ w) :
    score G ≤ a + 3*w/8 := by
  obtain ⟨_,hdeg,hm⟩ := saturated_profile hx R hr hs
  have h3 : (8:ℝ) * (∑ i, if (R i).d = 3 then ((R i).d:ℝ) else 0) =
      3 * Fintype.card G := by exact_mod_cast hm
  have h2 : (2:ℝ) * (∑ i, if Tetra (R i) then ((R i).d:ℝ) else 0) =
      Fintype.card G := by unfold tetraMass mass at hs; exact_mod_cast hs
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card G by positivity)
  calc
    _ = scale (Fintype.card G) * (Fintype.card G * D G) := by unfold score; ring
    _ ≤ scale (Fintype.card G) * (∑ i, cost (R i)) :=
      mul_le_mul_of_nonneg_left (D_fourier_bound R hr) (scale_pos _).le
    _ ≤ (∑ i, if Tetra (R i) then ((R i).d:ℝ) else 0) * (2*a) +
        (∑ i, if (R i).d = 3 then ((R i).d:ℝ) else 0) * w := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      have hn : 0 ≤ ((R i).d : ℝ) := by positivity
      by_cases ht : Tetra (R i)
      · have hp := mul_le_mul_of_nonneg_right (ha _ ht) hn
        unfold load at hp
        rw [cost, ite_eq_right (show (R i).d ≠ 1 by rw [ht.1]; decide),
          ite_eq_left ht, ite_eq_right (show (R i).d ≠ 3 by rw [ht.1]; decide)]
        linarith
      rw [ite_eq_right ht]
      rcases hdeg i ht with h | h
      · simp [cost,h]
      · have hp := mul_le_mul_of_nonneg_right (hw _ h) hn
        unfold load at hp
        rw [cost, ite_eq_right (show (R i).d ≠ 1 by rw [h]; decide), ite_eq_left h]
        linarith
    _ = _ := by linear_combination a * h2 + w / 8 * h3

end TotalProduct
