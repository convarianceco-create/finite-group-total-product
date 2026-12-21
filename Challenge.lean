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
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sharp deviation for the product of every element of a finite group

The sample space consists of all bijections from the positions to the group.
Every position contributes its element exactly once. The comparison measure
is uniform on the particular commutator coset fixed by abelianization.
The normalized deviation is the maximum absolute pointwise difference on that
coset, multiplied by $3^{3|G|/8}$. The theorems give its exact global maximum,
its four equality groups, the unique point of maximum deviation in those
groups, and a uniform strict bound for all other group orders.
-/

@[expose] public section

universe u

open scoped Classical
noncomputable section
namespace TotalProduct

variable {G : Type*} [Group G] [Fintype G]

/-- A random ordering is sampled uniformly from these bijections from the index set to the group. -/
abbrev Ordering (G : Type*) [Fintype G] := Fin (Fintype.card G) ≃ G

/-- Multiply the listed group elements from left to right. -/
def outcome (e : Ordering G) : G := (List.ofFn fun i => e i).prod

/-- The product coset determined by the product of all group elements in the abelianization. -/
def allowed (y : G) : Prop :=
  Abelianization.of y = ∏ g : G, Abelianization.of g

theorem outcome_allowed (e : Ordering G) : allowed (outcome e) := by
  unfold allowed outcome
  rw [map_list_prod, List.map_ofFn, List.prod_ofFn]
  exact Fintype.prod_equiv e _ _ (fun _ => rfl)

theorem allowed_nonempty (G : Type*) [Group G] [Fintype G] :
    (Finset.univ.filter (allowed (G := G))).Nonempty :=
  ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, outcome_allowed (Fintype.equivFin G).symm⟩⟩

variable [DecidableEq G]

/-- The number of orderings whose product is the specified element. -/
def ways (y : G) : ℕ := (Finset.univ.filter fun e : Ordering G => outcome e = y).card

/-- The probability of the indicated product among the equally likely orderings. -/
def prob (y : G) : ℝ := (ways y : ℝ) / (Fintype.card G).factorial

/-- The absolute deviation from the uniform mass on the product coset. -/
def point (y : G) : ℝ := |prob y - (Nat.card (commutator G) : ℝ)⁻¹|

/-- The greatest pointwise deviation over elements of the product coset. -/
def D (G : Type*) [Group G] [Fintype G] [DecidableEq G] : ℝ :=
  Finset.sup' _ (allowed_nonempty G) point

end TotalProduct

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace RegistryWitness

set_option backward.proofsInPublic true

/-- The normalization as a function of the group order. -/
noncomputable def scale (n : ℕ) : ℝ := Real.rpow 3 ((3 * n : ℝ) / 8)

/-- The normalized maximum deviation of the product distribution. -/
noncomputable def score (G : Type u) [Group G] [Fintype G] [DecidableEq G] :=
  scale (Fintype.card G) * TotalProduct.D G

/-- The quaternion group of order eight. -/
abbrev Q := QuaternionGroup 2
open QuaternionGroup

/-- The order-three quaternion automorphism permuting the three pairs of noncentral elements. -/
def rot : Q → Q
  | .a x => match x.val with
    | 1 => xa 0
    | 3 => xa 2
    | _ => a x
  | .xa x => match x.val with
    | 0 => xa 3
    | 1 => a 3
    | 2 => xa 1
    | _ => a 1

theorem rot_mul : ∀ x y : Q, rot (x * y) = rot x * rot y := by exact of_decide_eq_true rfl
theorem rot_three : ∀ x : Q, rot (rot (rot x)) = x := by exact of_decide_eq_true rfl

/-- false gives C₃ × C₃. true adds a carry, giving C₉. -/
structure P (c : Bool) where
  lo : ZMod 3
  hi : ZMod 3
  deriving DecidableEq, Fintype

/-- The carry for addition in the cyclic group of order nine when the first parameter is true. -/
def carry (c : Bool) (x y : ZMod 3) : ZMod 3 :=
  if c ∧ 3 ≤ x.val + y.val then 1 else 0

instance (c : Bool) : Mul (P c) where
  mul x y := ⟨x.lo + y.lo, x.hi + y.hi + carry c x.lo y.lo⟩

instance (c : Bool) : One (P c) := ⟨⟨0,0⟩⟩
instance (c : Bool) : Inv (P c) :=
  ⟨fun x => ⟨-x.lo,-x.hi - carry c (-x.lo) x.lo⟩⟩

instance (c : Bool) : CommGroup (P c) where
  mul_assoc := by cases c <;> exact of_decide_eq_true rfl
  mul_one := by cases c <;> exact of_decide_eq_true rfl
  one_mul := by cases c <;> exact of_decide_eq_true rfl
  inv_mul_cancel := by cases c <;> exact of_decide_eq_true rfl
  mul_comm := by cases c <;> exact of_decide_eq_true rfl

/-- A central element u in the second coordinate, with u² = (-1)^t. -/
structure M (t : Bool) where
  q : Q
  bit : Bool
  deriving DecidableEq, Fintype

/-- The central factor for multiplying the two lifts of the bit in the twisted quaternion extension. -/
def sign (t a b : Bool) : Q := if t && a && b then .a 2 else 1

instance (t : Bool) : Mul (M t) where
  mul x y := ⟨x.q * y.q * sign t x.bit y.bit, xor x.bit y.bit⟩

instance (t : Bool) : One (M t) := ⟨⟨1,false⟩⟩
instance (t : Bool) : Inv (M t) :=
  ⟨fun x => ⟨x.q⁻¹ * sign t x.bit x.bit,x.bit⟩⟩

theorem sign_comm : ∀ t a b x, sign t a b * x = x * sign t a b := by exact of_decide_eq_true rfl
theorem sign_assoc : ∀ t a b c,
    sign t a b * sign t (xor a b) c = sign t b c * sign t a (xor b c) := by exact of_decide_eq_true rfl

instance (t : Bool) : Group (M t) where
  mul_assoc := by
    intro x y z
    change M.mk (t:=t) (x.q * y.q * sign t x.bit y.bit * z.q * sign t (xor x.bit y.bit) z.bit) _ =
      M.mk (t:=t) (x.q * (y.q * z.q * sign t y.bit z.bit) * sign t x.bit (xor y.bit z.bit)) _
    congr 1
    · rw [mul_assoc (x.q * y.q), sign_comm, ← mul_assoc (x.q * y.q), mul_assoc (x.q * y.q * z.q),
          sign_assoc]
      simp only [mul_assoc]
    · exact Bool.xor_assoc _ _ _
  mul_one := by cases t <;> exact of_decide_eq_true rfl
  one_mul := by cases t <;> exact of_decide_eq_true rfl
  inv_mul_cancel := by cases t <;> exact of_decide_eq_true rfl

/-- The action of a residue modulo three by the corresponding power of the quaternion automorphism. -/
def turn (i : ZMod 3) (x : Q) : Q :=
  if i = 1 then rot x else if i = 2 then rot (rot x) else x

theorem turn_add : ∀ i j x, turn (i + j) x = turn i (turn j x) := by exact of_decide_eq_true rfl
theorem turn_zero : ∀ x, turn 0 x = x := by exact of_decide_eq_true rfl
theorem turn_mul : ∀ i x y, turn i (x * y) = turn i x * turn i y := by exact of_decide_eq_true rfl
theorem turn_sign : ∀ t i a b, turn i (sign t a b) = sign t a b := by exact of_decide_eq_true rfl

/-- The rotation acting on the quaternion coordinate and fixing the bit. -/
def aut (t : Bool) (i : ZMod 3) : MulAut (M t) where
  toFun x := ⟨turn i x.q,x.bit⟩
  invFun x := ⟨turn (-i) x.q,x.bit⟩
  left_inv x := by simp only [← turn_add, neg_add_cancel, turn_zero]
  right_inv x := by simp only [← turn_add, add_neg_cancel, turn_zero]
  map_mul' x y := by
    change M.mk (t:=t) (turn i (x.q * y.q * sign t x.bit y.bit)) _ =
      M.mk (t:=t) (turn i x.q * turn i y.q * sign t x.bit y.bit) _
    rw [turn_mul, turn_mul, turn_sign]
    rfl

/-- The action of the order-nine factor through its first coordinate modulo three. -/
def action (c t : Bool) : P c →* MulAut (M t) where
  toFun x := aut t x.lo
  map_one' := by
    apply MulEquiv.ext
    intro x
    exact congrArg (fun q => M.mk q x.bit) (turn_zero x.q)
  map_mul' x y := by
    apply MulEquiv.ext
    intro v
    exact congrArg (fun q => M.mk q v.bit) (turn_add x.lo y.lo v.q)

/-- The four extremal groups, indexed by the carry and central twist parameters. -/
abbrev W (c t : Bool) := M t ⋊[action c t] P c
/-- Enumerate the semidirect product by the product of the underlying finite sets. -/
instance instFintypeW (c t : Bool) : Fintype (W c t) :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

end RegistryWitness

namespace FiniteChecks

def num : Nat := 812216820601402379179596375396048948682547764087661273385630024912430630947
def den : Nat := 401700663575758256618001438687256165511749071307152544535602542147013225000

end FiniteChecks

namespace TotalProduct

noncomputable section

/-- The exact sharp constant as a rational number embedded in the reals. -/
def Cstar : ℝ := (FiniteChecks.num : ℝ) / FiniteChecks.den

end

end TotalProduct

namespace FiniteGroupTotalProduct

open TotalProduct RegistryWitness

/-- The global bound, exact equality classes, and strict gap at every other order. -/
theorem global_sharp {G : Type u} [Group G] [Fintype G] [DecidableEq G] :
    (3 : ℝ) ^ (3 * Fintype.card G) * D G ^ 8 ≤ Cstar ^ 8 ∧
    (RegistryWitness.score G = Cstar ↔ ∃ c t : Bool, Nonempty (G ≃* W c t)) ∧
    (Fintype.card G ≠ 144 → RegistryWitness.score G < 2021551 / 1000000) := by
  sorry

/-- The same upper bound in terms of normalized deviation. -/
theorem score_le_Cstar {G : Type u} [Group G] [Fintype G] [DecidableEq G] : RegistryWitness.score G ≤ Cstar := by
  sorry

/-- The constant is the least simultaneous upper bound for all finite groups. -/
theorem least_score_bound :
    IsLeast {b : ℝ | ∀ (K : Type) [Group K] [Fintype K] [DecidableEq K], RegistryWitness.score K ≤ b} Cstar := by
  sorry

/-- For any equality group, the identity is the unique point attaining the maximum on the product coset. -/
theorem unique_max_of_sharp {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (h : RegistryWitness.score G = Cstar) :
    ∀ y : G, allowed y → (point y = D G ↔ y = 1) := by
  sorry

/-- Every displayed group has order 144, attains the bound and has a unique maximizing point. -/
theorem attained (c t : Bool) :
    Fintype.card (W c t) = 144 ∧
    (3 : ℝ) ^ 54 * D (W c t) = Cstar ∧
    (∀ y : W c t, allowed y → (point y = D (W c t) ↔ y = 1)) := by
  sorry

/-- The two Boolean parameters distinguish all four isomorphism classes. -/
theorem iso_iff (c t c' t' : Bool) :
    Nonempty (W c t ≃* W c' t') ↔ c = c' ∧ t = t' := by
  sorry

/-- The displayed groups exhaust the groups of order 144 with quaternion derived subgroup. -/
theorem classify_iff {G : Type u} [Group G] [Fintype G] :
    (Fintype.card G = 144 ∧ Nonempty (Q ≃* commutator G)) ↔
    ∃ c t : Bool, Nonempty (W c t ≃* G) := by
  sorry

end FiniteGroupTotalProduct
