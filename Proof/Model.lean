module

public import Mathlib.GroupTheory.Abelianization.Finite
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The experiment of main.tex, §1. All group elements are labelled and used exactly once. -/
open scoped Classical
noncomputable section
namespace TotalProduct

variable {G : Type*} [Group G] [Fintype G]

abbrev Ordering (G : Type*) [Fintype G] := Fin (Fintype.card G) ≃ G

def outcome (e : Ordering G) : G := (List.ofFn fun i => e i).prod

def allowed (y : G) : Prop :=
  Abelianization.of y = ∏ g : G, Abelianization.of g

theorem outcome_allowed (e : Ordering G) : allowed (outcome e) := by
  unfold allowed outcome
  rw [map_list_prod, List.map_ofFn, List.prod_ofFn]
  exact Fintype.prod_equiv e _ _ (fun _ => rfl)

theorem allowed_iff (e : Ordering G) (y : G) :
    allowed y ↔ (outcome e)⁻¹ * y ∈ commutator G := by
  rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
  change Abelianization.of y = _ ↔ Abelianization.of (outcome e) = _
  rw [show Abelianization.of (outcome e) = _ from outcome_allowed e, eq_comm]

theorem allowed_nonempty (G : Type*) [Group G] [Fintype G] :
    (Finset.univ.filter (allowed (G := G))).Nonempty :=
  ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, outcome_allowed (Fintype.equivFin G).symm⟩⟩

def cosetEquiv (e : Ordering G) : commutator G ≃ {y : G // allowed y} where
  toFun k := ⟨outcome e * k, (allowed_iff e _).2 (by simp)⟩
  invFun y := ⟨(outcome e)⁻¹ * y, (allowed_iff e _).1 y.property⟩
  left_inv k := Subtype.ext (inv_mul_cancel_left _ _)
  right_inv y := Subtype.ext (mul_inv_cancel_left _ _)

theorem allowed_card (G : Type*) [Group G] [Fintype G] :
    (Finset.univ.filter (allowed (G := G))).card = Nat.card (commutator G) := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (cosetEquiv (Fintype.equivFin G).symm).symm

variable [DecidableEq G]

theorem orders_card (G : Type*) [Fintype G] [DecidableEq G] :
    Fintype.card (Ordering G) = (Fintype.card G).factorial := by
  rw [Fintype.card_equiv (Fintype.equivFin G).symm, Fintype.card_fin]

def ways (y : G) : ℕ := (Finset.univ.filter fun e : Ordering G => outcome e = y).card

def prob (y : G) : ℝ := (ways y : ℝ) / (Fintype.card G).factorial

theorem ways_sum (y : G) : ways y = ∑ e : Ordering G, if outcome e = y then 1 else 0 := by
  simp [ways]

theorem ways_total : ∑ y : G, ways y = (Fintype.card G).factorial := by
  simp_rw [ways_sum]
  rw [Finset.sum_comm]
  simp [orders_card]

theorem prob_total : ∑ y : G, prob y = 1 := by
  unfold prob
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, ways_total, mul_inv_cancel₀ (by positivity)]

theorem prob_nonneg (y : G) : 0 ≤ prob y := by unfold prob; positivity

theorem prob_zero {y : G} (hy : ¬ allowed y) : prob y = 0 := by
  have h : ∀ e : Ordering G, outcome e ≠ y := by
    intro e he
    exact hy (he ▸ outcome_allowed e)
  simp [prob, ways_sum, h]

def point (y : G) : ℝ := |prob y - (Nat.card (commutator G) : ℝ)⁻¹|

def D (G : Type*) [Group G] [Fintype G] [DecidableEq G] : ℝ :=
  Finset.sup' _ (allowed_nonempty G) point

theorem D_le {c : ℝ} : D G ≤ c ↔ ∀ y : G, allowed y → point y ≤ c := by
  simp [D, Finset.sup'_le_iff]

theorem point_le {y : G} (hy : allowed y) : point y ≤ D G :=
  D_le.mp le_rfl y hy

theorem D_attained (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    ∃ y : G, allowed y ∧ D G = point y := by
  obtain ⟨y, hy, h⟩ := Finset.exists_mem_eq_sup' (allowed_nonempty G) point
  exact ⟨y, (Finset.mem_filter.mp hy).2, h⟩

theorem D_nonneg (G : Type*) [Group G] [Fintype G] [DecidableEq G] : 0 ≤ D G := by
  obtain ⟨y, _, h⟩ := D_attained G
  rw [h]; exact abs_nonneg _

theorem abelian_D (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] : D G = 0 := by
  have hc : Nat.card (commutator G) = 1 := by simp [commutator_eq_bot]
  have ho (e : Ordering G) : outcome e = ∏ g : G, g := by
    unfold outcome
    rw [List.prod_ofFn]
    exact Fintype.prod_equiv e _ id (fun _ => rfl)
  obtain ⟨y, hy, h⟩ := D_attained G
  let e := (Fintype.equivFin G).symm
  rw [allowed_iff e, commutator_eq_bot, Subgroup.mem_bot, inv_mul_eq_one] at hy
  rw [h, ← hy]
  have hw : ways (outcome e) = (Fintype.card G).factorial := by
    simp [ways_sum, ho, orders_card]
  rw [point, prob, hw, div_self (by positivity), hc]
  simp

end TotalProduct
