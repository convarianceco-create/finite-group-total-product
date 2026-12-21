module

public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Proof.Model

/-! The concrete extremal groups as they appear in the public statement. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

universe u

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
