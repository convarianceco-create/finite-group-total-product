module

public import Proof.Coset
public import Proof.Witness
public import Proof.FiniteChecks

@[expose] public section

/-! Direct calculation on the derived subgroup of the four 144-element groups.
No character estimates or precomputed counts are used here. -/
open scoped Classical
noncomputable section
namespace TotalProduct

def Cstar : ℝ := (FiniteChecks.num : ℝ) / FiniteChecks.den

theorem Cstar_pos : 0 < Cstar := by
  have h₁ : 0 < FiniteChecks.num := by decide +kernel
  have h₂ := FiniteChecks.gap.1
  unfold Cstar
  positivity

def Upper (G : Type*) [Group G] [Fintype G] [DecidableEq G] : Prop :=
  (3 : ℝ) ^ (3 * Fintype.card G) * D G ^ 8 ≤ Cstar ^ 8

def Tight (G : Type*) [Group G] [Fintype G] [DecidableEq G] : Prop :=
  (3 : ℝ) ^ (3 * Fintype.card G) * D G ^ 8 = Cstar ^ 8

theorem abelian_upper (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] :
    Upper G ∧ ¬ Tight G := by
  have hc := Cstar_pos
  unfold Upper Tight
  rw [abelian_D]
  constructor
  · simp; positivity
  · simp; exact (pow_pos hc 8).ne

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem tight_144 (hn : Fintype.card G = 144) :
    Tight G ↔ (3 : ℝ)^54 * D G = Cstar := by
  have h : (0 : ℝ) ≤ 3^54 * D G := mul_nonneg (by positivity) (D_nonneg _)
  unfold Tight
  rw [hn, show 3 * 144 = 54 * 8 by decide, pow_mul, ← mul_pow]
  exact ⟨fun he => le_antisymm
    ((pow_le_pow_iff_left₀ h Cstar_pos.le (by decide : 8 ≠ 0)).mp he.le)
    ((pow_le_pow_iff_left₀ Cstar_pos.le h (by decide : 8 ≠ 0)).mp he.ge),
    fun he => congrArg (· ^ (8:ℕ)) he⟩

/-- Six conjugate points and two singled-out points in the allowed coset. -/
structure Octet (z : G) : Prop where
  card : Nat.card (commutator G) = 8
  mem : z ∈ commutator G
  ne : z ≠ 1
  orbit : ∀ x y : G, x ∈ commutator G → x ≠ 1 → x ≠ z →
      y ∈ commutator G → y ≠ 1 → y ≠ z → ∃ a, a * x * a⁻¹ = y

namespace Octet
variable {z : G} (o : Octet z)
include o

omit [DecidableEq G] in
theorem coset (y : G) : allowed y ↔ y ∈ commutator G :=
  allowed_even (by rw [o.card]; exact ⟨4, rfl⟩) y

theorem middle (y : G) (hy : allowed y) (h1 : y ≠ 1) (hz : y ≠ z) :
    6 * prob y + prob z + prob (1:G) = 1 := by
  let C := Finset.univ.filter (allowed (G := G))
  have c1 : (1:G) ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (o.coset _).mpr
    (Subgroup.one_mem _)⟩
  have cz : z ∈ C.erase 1 := Finset.mem_erase.mpr
    ⟨o.ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (o.coset _).mpr o.mem⟩⟩
  have sz : ((C.erase 1).erase z).card = 6 := by
    rw [Finset.card_erase_of_mem cz, Finset.card_erase_of_mem c1,
      show C.card = 8 from (allowed_card G).trans o.card]
  have eq : ∑ x ∈ (C.erase 1).erase z, prob x = 6 * prob y := by
    calc
      _ = ∑ _x ∈ (C.erase 1).erase z, prob y := by
        apply Finset.sum_congr rfl
        intro x hx
        obtain ⟨hxz,hx'⟩ := Finset.mem_erase.mp hx
        obtain ⟨hx1,hcx⟩ := Finset.mem_erase.mp hx'
        have hx0 := (o.coset x).mp (Finset.mem_filter.mp hcx).2
        obtain ⟨a,ha⟩ := o.orbit x y hx0 hx1 hxz ((o.coset _).mp hy) h1 hz
        exact (prob_conj a x).symm.trans (congrArg prob ha)
      _ = _ := by rw [Finset.sum_const,sz,nsmul_eq_mul]; norm_num
  rw [← eq, Finset.sum_erase_add _ _ cz, Finset.sum_erase_add _ _ c1]
  exact prob_sum_allowed

theorem D_eq_max : D G = max (point (1:G)) (point z) := by
  refine le_antisymm (D_le.mpr ?_) (max_le
    (point_le ((o.coset 1).mpr (Subgroup.one_mem _)))
    (point_le ((o.coset z).mpr o.mem)))
  intro y hy
  by_cases h1 : y = 1
  · rw [h1]; exact le_max_left _ _
  by_cases hz : y = z
  · rw [hz]; exact le_max_right _ _
  have h := o.middle y hy h1 hz
  simp only [point, o.card, Nat.cast_ofNat]
  generalize hm : max |prob (1:G) - (8:ℝ)⁻¹| |prob z - (8:ℝ)⁻¹| = m
  have ha := abs_le.mp (le_max_left _ _ |>.trans hm.le)
  have hb := abs_le.mp (le_max_right _ _ |>.trans hm.le)
  apply abs_le.mpr
  constructor <;> linarith

end Octet

def signedTwo (z : G) := prob (1:G) - prob z
def signedThree (z : G) := (4 * (prob (1:G) + prob z) - 1) / 3

theorem two_points (a b : ℝ) :
    max |a - (8:ℝ)⁻¹| |b - (8:ℝ)⁻¹| =
      |a-b| / 2 + 3 * |(4 * (a+b) - 1) / 3| / 8 := by
  rcases abs_cases (a-b) with ⟨ha,ha'⟩ | ⟨ha,ha'⟩ <;>
    rcases abs_cases ((4 * (a+b) - 1) / 3) with ⟨hb,hb'⟩ | ⟨hb,hb'⟩ <;>
      rw [ha,hb,abs_eq_max_neg,abs_eq_max_neg] <;>
      apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;>
      first | (refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith) |
        (first | exact Or.inl (Or.inl (by linarith)) | exact Or.inl (Or.inr (by linarith)) |
          exact Or.inr (Or.inl (by linarith)) | exact Or.inr (Or.inr (by linarith)))

theorem Octet.exact_D {z : G} (o : Octet z) :
    D G = |signedTwo z| / 2 + 3 * |signedThree z| / 8 := by
  rw [o.D_eq_max, point, point, o.card, Nat.cast_ofNat]
  exact two_points _ _

open TP144

theorem witness_octet (c t : Bool) : Octet (centralZ c t) :=
  ⟨card_commutator c t, (centralZ_transitive c t).1, (centralZ_transitive c t).2.1,
    (centralZ_transitive c t).2.2⟩

theorem witness_D (c t : Bool) :
    D (W c t) = |signedTwo (centralZ c t)| / 2 + 3 * |signedThree (centralZ c t)| / 8 :=
  (witness_octet c t).exact_D

end TotalProduct
