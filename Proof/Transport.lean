module

public import Proof.Model

@[expose] public section

open scoped Classical
noncomputable section
namespace TotalProduct
variable {G K : Type*} [Group G] [Fintype G] [Group K] [Fintype K]

omit [Fintype G] [Fintype K] in
theorem prod_relabel (φ : G ≃* K) (n m : ℕ) (h : n = m) (e : Fin n ≃ G) :
    (List.ofFn fun i => ((finCongr h).equivCongr φ.toEquiv e) i).prod =
      φ (List.ofFn fun i => e i).prod := by
  subst m
  rw [map_list_prod, List.map_ofFn]
  rfl

def relabel (φ : G ≃* K) : Ordering G ≃ Ordering K :=
  (finCongr (Fintype.card_congr φ.toEquiv)).equivCongr φ.toEquiv

theorem outcome_relabel (φ : G ≃* K) (e : Ordering G) :
    outcome (relabel φ e) = φ (outcome e) :=
  prod_relabel φ _ _ _ e

variable [DecidableEq G] [DecidableEq K]

theorem conj_sum {A : Type*} [AddCommMonoid A] (a : G) (f : G → A) :
    (∑ e : Ordering G, f (a * outcome e * a⁻¹)) = ∑ e : Ordering G, f (outcome e) := by
  apply Fintype.sum_equiv (relabel (MulAut.conj a))
  intro e
  rw [outcome_relabel, MulAut.conj_apply]

theorem ways_iso (φ : G ≃* K) (y : G) : ways (φ y) = ways y := by
  rw [ways_sum, ways_sum]
  symm
  apply Fintype.sum_equiv (relabel φ)
  intro e
  simp only [outcome_relabel, φ.injective.eq_iff]

theorem prob_iso (φ : G ≃* K) (y : G) : prob (φ y) = prob y := by
  unfold prob
  rw [ways_iso, Fintype.card_congr φ.toEquiv]

theorem prob_conj (a y : G) : prob (a * y * a⁻¹) = prob y :=
  prob_iso (MulAut.conj a) y

end TotalProduct
