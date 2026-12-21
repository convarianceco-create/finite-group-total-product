module

public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace TP144

abbrev Q := QuaternionGroup 2
open QuaternionGroup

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

theorem rot_mul : ∀ x y : Q, rot (x * y) = rot x * rot y := by decide +kernel
theorem rot_three : ∀ x : Q, rot (rot (rot x)) = x := by decide +kernel

/-- false gives C₃ × C₃. true adds a carry, giving C₉. -/
structure P (c : Bool) where
  lo : ZMod 3
  hi : ZMod 3
  deriving DecidableEq, Fintype

def carry (c : Bool) (x y : ZMod 3) : ZMod 3 :=
  if c ∧ 3 ≤ x.val + y.val then 1 else 0

instance (c : Bool) : Mul (P c) where
  mul x y := ⟨x.lo + y.lo, x.hi + y.hi + carry c x.lo y.lo⟩

instance (c : Bool) : One (P c) := ⟨⟨0,0⟩⟩
instance (c : Bool) : Inv (P c) :=
  ⟨fun x => ⟨-x.lo,-x.hi - carry c (-x.lo) x.lo⟩⟩

instance (c : Bool) : CommGroup (P c) where
  mul_assoc := by cases c <;> decide +kernel
  mul_one := by cases c <;> decide +kernel
  one_mul := by cases c <;> decide +kernel
  inv_mul_cancel := by cases c <;> decide +kernel
  mul_comm := by cases c <;> decide +kernel

/-- A central element u in the second coordinate, with u² = (-1)^t. -/
structure M (t : Bool) where
  q : Q
  bit : Bool
  deriving DecidableEq, Fintype

def sign (t a b : Bool) : Q := if t && a && b then .a 2 else 1

instance (t : Bool) : Mul (M t) where
  mul x y := ⟨x.q * y.q * sign t x.bit y.bit, xor x.bit y.bit⟩

instance (t : Bool) : One (M t) := ⟨⟨1,false⟩⟩
instance (t : Bool) : Inv (M t) :=
  ⟨fun x => ⟨x.q⁻¹ * sign t x.bit x.bit,x.bit⟩⟩

theorem sign_comm : ∀ t a b x, sign t a b * x = x * sign t a b := by decide +kernel
theorem sign_assoc : ∀ t a b c,
    sign t a b * sign t (xor a b) c = sign t b c * sign t a (xor b c) := by decide +kernel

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
  mul_one := by cases t <;> decide +kernel
  one_mul := by cases t <;> decide +kernel
  inv_mul_cancel := by cases t <;> decide +kernel

def turn (i : ZMod 3) (x : Q) : Q :=
  if i = 1 then rot x else if i = 2 then rot (rot x) else x

theorem turn_add : ∀ i j x, turn (i + j) x = turn i (turn j x) := by decide +kernel
theorem turn_zero : ∀ x, turn 0 x = x := by decide +kernel
theorem turn_mul : ∀ i x y, turn i (x * y) = turn i x * turn i y := by decide +kernel
theorem turn_sign : ∀ t i a b, turn i (sign t a b) = sign t a b := by decide +kernel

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

abbrev W (c t : Bool) := M t ⋊[action c t] P c
instance instFintypeW (c t : Bool) : Fintype (W c t) :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

theorem card (c t : Bool) : Fintype.card (W c t) = 144 := by
  rw [Fintype.card_congr SemidirectProduct.equivProd, Fintype.card_prod]
  cases c <;> cases t <;> decide +kernel

open scoped commutatorElement

/-- The quaternion subgroup of each witness. -/
def emb (c t : Bool) : Q →* W c t where
  toFun x := ⟨⟨x,false⟩,1⟩
  map_one' := rfl
  map_mul' x y := by
    apply SemidirectProduct.ext
    · change M.mk (t:=t) (x*y) false =
        M.mk (t:=t) (x * turn 0 y * sign t false false) false
      rw [turn_zero, show sign t false false = 1 by cases t <;> rfl, mul_one]
    · exact (one_mul (1 : P c)).symm

theorem emb_inj (c t : Bool) : Function.Injective (emb c t) := by
  intro x y h
  exact congrArg (fun z : W c t => z.left.q) h

/-- A quaternion followed by a lift of a cyclic rotation. -/
def liftQ (c t : Bool) (x : Q) (i : ZMod 3) : W c t := ⟨⟨x,false⟩,⟨i,0⟩⟩

theorem swap_emb (c t : Bool) (x v r : Q) (i : ZMod 3)
    (h : v * turn i x = r * v) :
    liftQ c t v i * emb c t x = emb c t r * liftQ c t v i := by
  apply SemidirectProduct.ext
  · change M.mk (t:=t) (v * turn i x * sign t false false) false =
      M.mk (t:=t) (r * turn 0 v * sign t false false) false
    rw [turn_zero, h]
  · change (liftQ c t v i).right * 1 = 1 * (liftQ c t v i).right
    rw [one_mul, mul_one]

theorem q_comm : ∀ q : Q, ∃ (v w : Q) (i : ZMod 3), v * turn i w = (q*w)*v := by
  decide +kernel

theorem emb_mem (c t : Bool) (q : Q) : emb c t q ∈ commutator (W c t) := by
  obtain ⟨v,w,i,h⟩ := q_comm q
  have e : ⁅liftQ c t v i, emb c t w⁆ = emb c t q := by
    rw [commutatorElement_def, swap_emb c t w v _ i h, mul_inv_cancel_right, map_mul, mul_inv_cancel_right]
  rw [← e, commutator_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem mul_bit (c t : Bool) (x y : W c t) :
    (x*y).left.bit = xor x.left.bit y.left.bit := rfl

theorem inv_bit (c t : Bool) (x : W c t) : x⁻¹.left.bit = x.left.bit := rfl

theorem derived_eq (c t : Bool) : commutator (W c t) = (emb c t).range := by
  apply le_antisymm
  · rw [commutator_def]
    refine Subgroup.commutator_le.mpr ?_
    intro x _ y _
    refine ⟨(⁅x,y⁆ : W c t).left.q, ?_⟩
    apply SemidirectProduct.ext
    · have b : (⁅x,y⁆ : W c t).left.bit = false := by
        simp only [commutatorElement_def, mul_bit, inv_bit]
        cases x.left.bit <;> cases y.left.bit <;> rfl
      change M.mk (t:=t) _ false = _
      rw [← b]
    · change (1 : P c) = _
      simp only [commutatorElement_def, SemidirectProduct.mul_right, SemidirectProduct.inv_right]
      rw [mul_comm x.right y.right, mul_inv_cancel_right, mul_inv_cancel]
  · rintro _ ⟨q,rfl⟩
    exact emb_mem c t q

def derivedEquiv (c t : Bool) : Q ≃* commutator (W c t) where
  toFun q := ⟨emb c t q, emb_mem c t q⟩
  invFun x := x.val.left.q
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    have h : x.val ∈ (emb c t).range := (derived_eq c t).le x.property
    obtain ⟨q,hq⟩ := h
    change emb c t x.val.left.q = x.val
    rw [← hq]
    rfl
  map_mul' x y := Subtype.ext (map_mul (emb c t) _ _)

theorem card_commutator (c t : Bool) : Nat.card (commutator (W c t)) = 8 := by
  rw [← Nat.card_congr (derivedEquiv c t).toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card]

def centralZ (c t : Bool) : W c t := emb c t (a 2)

theorem centralZ_transitive (c t : Bool) :
    centralZ c t ∈ commutator (W c t) ∧ centralZ c t ≠ 1 ∧
    ∀ x y : W c t, x ∈ commutator _ → x ≠ 1 → x ≠ centralZ c t →
       y ∈ commutator _ → y ≠ 1 → y ≠ centralZ c t → ∃ a, a * x * a⁻¹ = y := by
  refine ⟨emb_mem c t _,fun h => ?_, ?_⟩
  · have hz : (a 2 : Q) ≠ 1 := by decide +kernel
    exact hz (emb_inj c t (h.trans (map_one (emb c t)).symm))
  intro x y hx hx1 hxz hy hy1 hyz
  rw [derived_eq] at hx hy
  obtain ⟨q,rfl⟩ := hx
  obtain ⟨r,rfl⟩ := hy
  have trans : ∀ q r : Q, q ≠ 1 → q ≠ a 2 → r ≠ 1 → r ≠ a 2 →
      ∃ (v : Q) (i : ZMod 3), v * turn i q = r * v := by decide +kernel
  obtain ⟨v,i,h⟩ := trans q r (by rintro rfl; exact hx1 (map_one _))
    (fun h => hxz (congrArg (emb c t) h)) (by rintro rfl; exact hy1 (map_one _))
    (fun h => hyz (congrArg (emb c t) h))
  exact ⟨liftQ c t v i, by rw [swap_emb c t q v r i h, mul_inv_cancel_right]⟩

theorem transitive (c t : Bool) :
    ∃ z : W c t, z ∈ commutator (W c t) ∧ z ≠ 1 ∧
    ∀ x y : W c t, x ∈ commutator _ → x ≠ 1 → x ≠ z →
       y ∈ commutator _ → y ≠ 1 → y ≠ z → ∃ a, a * x * a⁻¹ = y := by
  exact ⟨centralZ c t,centralZ_transitive c t⟩

/-- The central lift that distinguishes the two choices of twist. -/
def u (c t : Bool) : W c t := ⟨⟨1,true⟩,1⟩

theorem u_sq (c t : Bool) : u c t ^ 2 = if t then centralZ c t else 1 := by
  cases c <;> cases t <;> decide +kernel

theorem u_four (c t : Bool) : u c t ^ 4 = 1 := by
  cases c <;> cases t <;> decide +kernel

theorem u_comm (c t : Bool) : ∀ x : W c t, x * u c t = u c t * x := by
  cases c <;> cases t <;> decide +kernel

def Twelve (G : Type) [Group G] : Prop := ∀ x : G, x^12 = 1
def CentralFour (G : Type) [Group G] : Prop :=
  ∃ x : G, x^4 = 1 ∧ x^2 ≠ 1 ∧ ∀ y, y*x = x*y

theorem twelve_iff (c t : Bool) : Twelve (W c t) ↔ c = false := by
  constructor
  · intro h
    cases c
    · rfl
    · let x : W true t := ⟨1,⟨1,0⟩⟩
      have r := congrArg (fun z : W true t => z.right) (h x)
      have hproj : x.right^12 = (1 : P true) := (map_pow
        (SemidirectProduct.rightHom : W true t →* P true) x 12).symm.trans r
      have ne : (⟨1,0⟩ : P true)^12 ≠ 1 := by decide +kernel
      exact False.elim (ne hproj)
  · rintro rfl x
    have hpow : ∀ y : M t, y ^ 4 = 1 := by cases t <;> decide +kernel
    have h3 : ∀ y : P false, y ^ 3 = 1 := by decide +kernel
    have hr : (x^3).right = 1 :=
      (map_pow (SemidirectProduct.rightHom : W false t →* P false) x 3).trans (h3 _)
    have he : x^3 = SemidirectProduct.inl (x^3).left :=
      SemidirectProduct.ext rfl hr
    rw [show 12 = 3*4 by rfl, pow_mul, he, ← map_pow, hpow, map_one]

theorem centralFour_iff (c t : Bool) : CentralFour (W c t) ↔ t = true := by
  constructor
  · rintro ⟨x,h4,h2,hcomm⟩
    cases t
    · have h4p : ∀ p : P c, p^4 = 1 → p = 1 := by cases c <;> decide +kernel
      have hr : x.right = 1 := h4p _ ((map_pow
        (SemidirectProduct.rightHom : W c false →* P c) x 4).symm.trans
          (congrArg (fun y : W c false => y.right) h4))
      have he : x = SemidirectProduct.inl x.left := SemidirectProduct.ext rfl hr
      have hM : ∀ p : M false, (∀ v, v*p = p*v) → p^2 = 1 := by decide +kernel
      have hleft : ∀ v, v*x.left = x.left*v := by
        intro v
        apply (SemidirectProduct.inl_injective (φ := action c false))
        rw [map_mul, map_mul, ← he, hcomm]
      exact False.elim (h2 (by
        conv => lhs; arg 1; rw [he]
        rw [← map_pow, hM _ hleft, map_one]))
    · rfl
  · rintro rfl
    exact ⟨u c true,u_four c true,by rw [u_sq]; exact (centralZ_transitive c true).2.1, u_comm c true⟩

theorem transfer12 {G K : Type} [Group G] [Group K] (e : G ≃* K)
    (h : Twelve G) : Twelve K := by
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [← map_pow, h x, map_one]

theorem transfer4 {G K : Type} [Group G] [Group K] (e : G ≃* K)
    (h : CentralFour G) : CentralFour K := by
  obtain ⟨x,h4,h2,hx⟩ := h
  refine ⟨e x,by rw [← map_pow,h4,map_one],?_,?_⟩
  · rw [← map_pow, ← map_one e]
    exact fun h => h2 (e.injective h)
  intro y
  obtain ⟨a,rfl⟩ := e.surjective y
  rw [← map_mul, ← map_mul, hx]

theorem iso_iff (c t c' t' : Bool) :
    Nonempty (W c t ≃* W c' t') ↔ c = c' ∧ t = t' := by
  constructor
  · rintro ⟨e⟩
    have hc : c = false ↔ c' = false :=
      (twelve_iff c t).symm.trans ((Iff.intro (transfer12 e) (transfer12 e.symm)).trans (twelve_iff c' t'))
    have ht : t = true ↔ t' = true :=
      (centralFour_iff c t).symm.trans ((Iff.intro (transfer4 e) (transfer4 e.symm)).trans
        (centralFour_iff c' t'))
    constructor
    · cases c <;> cases c' <;> simp_all
    · cases t <;> cases t' <;> simp_all
  · rintro ⟨rfl,rfl⟩
    exact ⟨MulEquiv.refl _⟩

end TP144
