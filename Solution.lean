module

public import Proof.WGIcosahedralComplete
public import Proof.RegistryWitness

/-! The proof declarations compared with the standalone statement file. -/

public section

namespace FiniteGroupTotalProduct

open TotalProduct RegistryWitness

universe u

private def toKernel (c t : Bool) : W c t ≃* TP144.W c t where
  toFun x := ⟨⟨x.left.q, x.left.bit⟩, ⟨x.right.lo, x.right.hi⟩⟩
  invFun x := ⟨⟨x.left.q, x.left.bit⟩, ⟨x.right.lo, x.right.hi⟩⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl
  map_mul' x y := rfl

private theorem score_eq (G : Type u) [Group G] [Fintype G] [DecidableEq G] :
    RegistryWitness.score G = TotalProduct.score G := rfl

/-- The global bound, exact equality classes, and strict gap at every other order. -/
theorem global_sharp {G : Type u} [Group G] [Fintype G] [DecidableEq G] :
    (3 : ℝ) ^ (3 * Fintype.card G) * D G ^ 8 ≤ Cstar ^ 8 ∧
    (RegistryWitness.score G = Cstar ↔ ∃ c t : Bool, Nonempty (G ≃* W c t)) ∧
    (Fintype.card G ≠ 144 → RegistryWitness.score G < 2021551 / 1000000) := by
  obtain ⟨bound, equality, gap⟩ := TotalProduct.global_sharp (G := G)
  refine ⟨bound, ?_, gap⟩
  rw [score_eq G, equality]
  constructor
  · rintro ⟨c,t,⟨e⟩⟩
    exact ⟨c,t,⟨e.trans (toKernel c t).symm⟩⟩
  · rintro ⟨c,t,⟨e⟩⟩
    exact ⟨c,t,⟨e.trans (toKernel c t)⟩⟩

/-- The same upper bound in terms of normalized deviation. -/
theorem score_le_Cstar {G : Type u} [Group G] [Fintype G] [DecidableEq G] : RegistryWitness.score G ≤ Cstar :=
  TotalProduct.score_le_Cstar

/-- The constant is the least simultaneous upper bound for all finite groups. -/
theorem least_score_bound :
    IsLeast {b : ℝ | ∀ (K : Type) [Group K] [Fintype K] [DecidableEq K], RegistryWitness.score K ≤ b} Cstar :=
  TotalProduct.least_score_bound

/-- For any equality group, the identity is the unique point attaining the maximum on the product coset. -/
theorem unique_max_of_sharp {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (h : RegistryWitness.score G = Cstar) :
    ∀ y : G, allowed y → (point y = D G ↔ y = 1) :=
  TotalProduct.unique_max_of_sharp h

/-- Every displayed group has order 144, attains the bound and has a unique maximizing point. -/
theorem attained (c t : Bool) :
    Fintype.card (W c t) = 144 ∧
    (3 : ℝ) ^ 54 * D (W c t) = Cstar ∧
    (∀ y : W c t, allowed y → (point y = D (W c t) ↔ y = 1)) := by
  let e := toKernel c t
  obtain ⟨card, deviation, unique⟩ := TotalProduct.attained c t
  refine ⟨(Fintype.card_congr e.toEquiv).trans card, ?_, ?_⟩
  · rw [TotalProduct.D_iso e]
    exact deviation
  · intro y hy
    rw [← TotalProduct.point_iso e y, TotalProduct.D_iso e,
      unique (e y) ((TotalProduct.allowed_iso e y).2 hy)]
    exact ⟨fun h => e.injective (h.trans e.map_one.symm), fun h => h ▸ e.map_one⟩

/-- The two Boolean parameters distinguish all four isomorphism classes. -/
theorem iso_iff (c t c' t' : Bool) :
    Nonempty (W c t ≃* W c' t') ↔ c = c' ∧ t = t' := by
  rw [← TP144.iso_iff c t c' t']
  exact ⟨fun ⟨e⟩ => ⟨(toKernel c t).symm.trans (e.trans (toKernel c' t'))⟩,
    fun ⟨e⟩ => ⟨(toKernel c t).trans (e.trans (toKernel c' t').symm)⟩⟩

/-- The displayed groups exhaust the groups of order 144 with quaternion derived subgroup. -/
theorem classify_iff {G : Type u} [Group G] [Fintype G] :
    (Fintype.card G = 144 ∧ Nonempty (Q ≃* commutator G)) ↔
    ∃ c t : Bool, Nonempty (W c t ≃* G) := by
  rw [TP144.classify_iff]
  constructor
  · rintro ⟨c,t,⟨e⟩⟩
    exact ⟨c,t,⟨(toKernel c t).trans e⟩⟩
  · rintro ⟨c,t,⟨e⟩⟩
    exact ⟨c,t,⟨(toKernel c t).symm.trans e⟩⟩

end FiniteGroupTotalProduct
