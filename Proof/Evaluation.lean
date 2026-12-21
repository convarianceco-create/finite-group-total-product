module

public import Proof.Coeff
public import Proof.Upper

@[expose] public section

/-! Exact interface to the two OPEN coefficient evaluations.
No probabilities or character identities occur in the two remaining inputs. -/
open scoped Classical
noncomputable section
namespace TP144
open TotalProduct
set_option maxHeartbeats 1200000

def val2 : ℝ := 2 * FiniteChecks.a144 / ((FiniteChecks.d144 : ℝ) * 3^54)
def val3 : ℝ := 4632260320354932472033501644025779101 /
    4067219218704552348257264566708468675806459346984919513422975739238508903125

theorem val2_pos : 0 < val2 := by
  norm_num [val2,FiniteChecks.a144,FiniteChecks.d144]
theorem val3_pos : 0 < val3 := by norm_num [val3]
theorem values_exact : (3:ℝ)^54 * (val2 / 2 + 3 * val3 / 8) = Cstar := by
  norm_num [val2,val3,FiniteChecks.a144,FiniteChecks.d144,Cstar,FiniteChecks.num,FiniteChecks.den]

/-- These are the two concrete polynomial calculations still required, not axioms. -/
def Eval2 : Prop :=
  (Nat.factorial 12 : ℂ)^12 * traceCoeff S = (val2 : ℂ) * (2 * Nat.factorial 144)
def Eval3 : Prop :=
  (Nat.factorial 12 : ℂ)^12 * traceCoeff T = (val3 : ℂ) * (3 * Nat.factorial 144)

theorem values_iff (c t : Bool) :
    Eval2 ∧ Eval3 ↔ signedTwo (centralZ c t) = val2 ∧ signedThree (centralZ c t) = val3 := by
  have hf : (Nat.factorial 144 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  rw [← Complex.ofReal_inj (z := signedTwo (centralZ c t)),
    ← Complex.ofReal_inj (z := signedThree (centralZ c t)),
    signed_two_coeff, signed_three_coeff,
    div_eq_iff (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hf),
    div_eq_iff (mul_ne_zero (by norm_num : (3 : ℂ) ≠ 0) hf)]
  rfl

theorem sharp_if_evaluated (e2 : Eval2) (e3 : Eval3) (c t : Bool) :
    Tight (W c t) := by
  obtain ⟨h₂,h₃⟩ := (values_iff c t).mp ⟨e2,e3⟩
  rw [tight_144 (card c t), witness_D, h₂,h₃,abs_of_pos val2_pos,abs_of_pos val3_pos]
  exact values_exact

theorem unique_of_positive {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {z : G} (o : Octet z) (hp : 0 < signedTwo z) (hq : 0 < signedThree z) :
    ∀ y : G, allowed y → (point y = D G ↔ y = 1) := by
  intro y hy
  have he := o.exact_D
  rw [abs_of_pos hp, abs_of_pos hq] at he
  unfold signedTwo signedThree at *
  simp only [point,o.card,Nat.cast_ofNat]
  by_cases h1 : y = 1
  · subst y
    rw [abs_of_pos (by linarith : 0 < prob (1:G) - (8:ℝ)⁻¹)]
    exact iff_of_true (by linarith) rfl
  · refine iff_of_false ?_ h1
    apply ne_of_lt
    apply abs_lt.mpr
    by_cases hz : y = z
    · subst y; constructor <;> linarith
    · have hm := o.middle y hy h1 hz
      constructor <;> linarith

theorem unique_if_evaluated (e2 : Eval2) (e3 : Eval3) (c t : Bool) :
    ∀ y : W c t, allowed y → (point y = D (W c t) ↔ y = 1) := by
  obtain ⟨h₂,h₃⟩ := (values_iff c t).mp ⟨e2,e3⟩
  exact unique_of_positive (witness_octet c t) (h₂.symm ▸ val2_pos) (h₃.symm ▸ val3_pos)

def Candidate (G : Type*) [Group G] : Prop := ∃ c t : Bool, Nonempty (G ≃* W c t)

theorem candidate_tight {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (e2 : Eval2) (e3 : Eval3) (h : Candidate G) : Tight G := by
  obtain ⟨c,t,⟨e⟩⟩ := h
  unfold Tight
  rw [Fintype.card_congr e.toEquiv, D_iso e]
  exact sharp_if_evaluated e2 e3 c t

theorem candidates_distinct (c t d s : Bool) :
    Nonempty (W c t ≃* W d s) ↔ c = d ∧ t = s := iso_iff _ _ _ _

end TP144
