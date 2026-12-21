module

public import Proof.Witness
public import Mathlib.GroupTheory.Abelianization.Finite
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace TP144
open QuaternionGroup
open scoped commutatorElement
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {G : Type*} [Group G] {c t : Bool}

/-- Algebraic input only. The first map identifies the derived group with Q₈;
the second presents a Sylow 3-subgroup with its specified cyclic action.
No central extension generator and no normal form for G are assumed. -/
structure Frame (G : Type*) [Group G] (c : Bool) where
  i : Q →* G
  inj : Function.Injective i
  derived : i.range = commutator G
  j : P c →* G
  injP : Function.Injective j
  action : ∀ p q, j p * i q * (j p)⁻¹ = i (turn p.lo q)
  cyclicAction : ∀ x : G, ∃ (v : Q) (a : ZMod 3),
    ∀ q, x * i q * x⁻¹ = i (v * turn a q * v⁻¹)

namespace Frame

variable (f : Frame G c)
theorem ab_iff (x : G) : Abelianization.of x = 1 ↔ ∃ q, f.i q = x := by
  rw [← MonoidHom.mem_ker, Abelianization.ker_of, ← f.derived]
  rfl

theorem ab_i (q : Q) : Abelianization.of (f.i q) = 1 := (f.ab_iff _).mpr ⟨q,rfl⟩

theorem p9 : ∀ p : P c, p ^ 9 = 1 := by cases c <;> decide +kernel

theorem j9 (p : P c) : f.j p ^ 9 = 1 := by rw [← map_pow,p9,map_one]

/-- The commutator embedding and the 3-part intersect trivially. -/
theorem sep (p : P c) (h : Abelianization.of (f.j p) = 1) : p = 1 := by
  obtain ⟨q,hq⟩ := (f.ab_iff _).mp h
  have h4 : f.j p ^ 4 = 1 := by
    rw [← hq, ← map_pow, show q ^ 4 = 1 from (show ∀ v : Q, v ^ 4 = 1 by decide +kernel) q,
      map_one]
  have h9 := f.j9 p
  rw [show 9 = 4*2+1 by rfl, pow_succ, pow_mul, h4, one_pow, one_mul] at h9
  exact f.injP (h9.trans f.j.map_one.symm)

private theorem inner_sq_only :
    ∀ (a : ZMod 3) (w : Q), (∀ q : Q, turn a (turn a q) = w*q*w⁻¹) → a=0 := by
  decide +kernel

include f in
theorem derived_size : Nat.card (commutator G) = 8 := by
  rw [← f.derived]
  let e := Equiv.ofInjective f.i f.inj
  change Nat.card (Set.range f.i) = _
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, QuaternionGroup.card]

/-- Lift the abelianization's involution, then correct its action via Q₈. -/
theorem lift_involution [Fintype G] (n : Fintype.card G = 144) :
    ∃ u : G, Abelianization.of u ≠ 1 ∧ Abelianization.of (u^2) = 1 ∧
      ∀ q, u * f.i q = f.i q * u := by
  have hn : Nat.card (Abelianization G) = 18 := by
    have hl := (commutator G).card_eq_card_quotient_mul_card_subgroup
    change Nat.card G = Nat.card (Abelianization G) * _ at hl
    rw [f.derived_size, Nat.card_eq_fintype_card, n] at hl
    omega
  obtain ⟨d,hd⟩ := exists_prime_orderOf_dvd_card' (G := Abelianization G) 2 (by rw [hn]; decide)
  have hdne : d ≠ 1 := by intro h; rw [h,orderOf_one] at hd; contradiction
  have hd2 : d^2 = 1 := by rw [← hd,pow_orderOf_eq_one]
  have onto : Function.Surjective (Abelianization.of : G →* Abelianization G) :=
    QuotientGroup.mk_surjective
  obtain ⟨x,rfl⟩ := onto d
  obtain ⟨v,a,h⟩ := f.cyclicAction x
  let u := (f.i v)⁻¹ * x
  have hu : Abelianization.of u = Abelianization.of x := by
    simp [u,f.ab_i]
  have hu2 : Abelianization.of (u^2) = 1 := by rw [map_pow,hu,hd2]
  have hact (q : Q) : u * f.i q * u⁻¹ = f.i (turn a q) := by
    have eq := h q
    rw [map_mul,map_mul,map_inv] at eq
    calc
      _ = (f.i v)⁻¹ * (x * f.i q * x⁻¹) * f.i v := by unfold u; group
      _ = _ := by rw [eq]; group
  obtain ⟨w,hw⟩ := (f.ab_iff _).mp hu2
  have az : a = 0 := by
    apply inner_sq_only a w
    intro q
    apply f.inj
    rw [← hact, ← hact, map_mul, map_mul, map_inv, hw, sq]
    group
  refine ⟨u,hu ▸ hdne,hu2,fun q => ?_⟩
  have hh := hact q
  rw [az,turn_zero,mul_inv_eq_iff_eq_mul] at hh
  exact hh

theorem uTwist (u : G) (h2 : Abelianization.of (u^2) = 1)
    (h : ∀ q, u * f.i q = f.i q * u) :
    ∃ t : Bool, f.i (sign t true true) = u^2 := by
  obtain ⟨q,hq⟩ := (f.ab_iff _).mp h2
  have hz : ∀ v, q * v = v * q := by
    intro v
    apply f.inj
    rw [map_mul,map_mul,hq]
    exact (show Commute u (f.i v) from h v).pow_left 2
  have finite : ∀ q : Q, (∀ v, q * v = v * q) → ∃ t : Bool, sign t true true = q := by decide +kernel
  obtain ⟨t,ht⟩ := finite _ hz
  exact ⟨t,by rw [ht,hq]⟩

theorem uComm (u : G) (h : ∀ q, u * f.i q = f.i q * u)
    (ht : f.i (sign t true true) = u^2) (p : P c) :
    u * f.j p = f.j p * u := by
  have hz : f.j p * u^2 = u^2 * f.j p := by
    rw [← ht, ← mul_inv_eq_iff_eq_mul, f.action, turn_sign]
  have hconj : Abelianization.of (u * f.j p * u⁻¹ * (f.j p)⁻¹) = 1 := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv,
      mul_comm (Abelianization.of u), mul_inv_cancel_right,mul_inv_cancel]
  obtain ⟨q,hq⟩ := (f.ab_iff _).mp hconj
  have hq' : u * f.j p * u⁻¹ = f.i q * f.j p := by rw [hq]; group
  have hh : f.i (q*q) = 1 := by
    rw [map_mul]
    apply mul_right_cancel (b := f.j p)
    calc
      _ = u * (u * f.j p * u⁻¹) * u⁻¹ := by
        rw [hq',← mul_assoc u, h, mul_assoc (f.i q) u, mul_assoc (f.i q) (u*f.j p), hq',mul_assoc]
      _ = u^2 * f.j p * (u^2)⁻¹ := by rw [sq]; group
      _ = _ := by rw [← hz,mul_inv_cancel_right,one_mul]
  have hq2 : q*q=1 := f.inj (hh.trans f.i.map_one.symm)
  have hfix : ∀ q : Q, q*q=1 → ∀ a, turn a q = q := by decide +kernel
  have comm : Commute (f.j p) (f.i q) := by
    change f.j p * f.i q = f.i q * f.j p
    rw [← mul_inv_eq_iff_eq_mul, f.action,hfix _ hq2]
  have e := congrArg (fun x : G => x^9) hq'
  change (u*f.j p*u⁻¹)^9 = (f.i q*f.j p)^9 at e
  rw [conj_pow,comm.symm.mul_pow,f.j9,mul_one,mul_inv_cancel,mul_one,← map_pow,
    show q^9=q by rw [show 9 = 2*4+1 by rfl,pow_succ,pow_mul,sq,hq2,one_pow,one_mul]] at e
  rw [← mul_inv_eq_iff_eq_mul,hq',← e,one_mul]

/-- The two-fold extension of Q is represented using a central square root. -/
def embedM (u : G) (h : ∀ q, u * f.i q = f.i q * u)
    (ht : f.i (sign t true true) = u^2) : M t →* G where
  toFun x := f.i x.q * u ^ x.bit.toNat
  map_one' := by
    change f.i 1 * u ^ 0 = 1
    rw [map_one,pow_zero,mul_one]
  map_mul' x y := by
    change f.i (x.q * y.q * sign t x.bit y.bit) * u ^ (xor x.bit y.bit).toNat = _
    rw [map_mul,map_mul,mul_assoc (f.i x.q * f.i y.q)]
    have hs : f.i (sign t x.bit y.bit) * u ^ (xor x.bit y.bit).toNat =
        u ^ x.bit.toNat * u ^ y.bit.toNat := by
      cases x.bit <;> cases y.bit <;>
        simp [Bool.toNat,ht, show sign t false false = 1 by cases t <;> rfl,
          show sign t true false = 1 by cases t <;> rfl,
          show sign t false true = 1 by cases t <;> rfl,sq]
    have hc := (show Commute u (f.i y.q) from h _).pow_left x.bit.toNat
    rw [hs,mul_assoc,mul_assoc,← mul_assoc (u ^ x.bit.toNat),hc.eq,mul_assoc]

def embedW (u : G) (h : ∀ q, u * f.i q = f.i q * u)
    (ht : f.i (sign t true true) = u^2) : W c t →* G :=
  SemidirectProduct.lift (f.embedM u h ht) f.j (by
    intro p
    apply MonoidHom.ext
    intro x
    change f.i (turn p.lo x.q) * u ^ x.bit.toNat =
      f.j p * (f.i x.q * u ^ x.bit.toNat) * (f.j p)⁻¹
    have hc := (show Commute u (f.j p) from f.uComm u h ht p).pow_left x.bit.toNat
    rw [← f.action,← mul_assoc, mul_assoc _ (f.j p)⁻¹, hc.inv_right.eq.symm]
    simp only [mul_assoc])

include f in
theorem classify [Fintype G] (hn : Fintype.card G = 144) :
    ∃ t : Bool, Nonempty (W c t ≃* G) := by
  obtain ⟨u,hu,h2,h⟩ := f.lift_involution hn
  obtain ⟨t,ht⟩ := f.uTwist u h2 h
  let k := f.embedW u h ht
  refine ⟨t, ⟨MulEquiv.ofBijective k ?_⟩⟩
  rw [Fintype.bijective_iff_injective_and_card, card, hn]
  refine ⟨(injective_iff_map_eq_one k).mpr ?_,rfl⟩
  rintro ⟨⟨q,b⟩,p⟩ hx
  change f.i q * u ^ b.toNat * f.j p = 1 at hx
  have ha := congrArg Abelianization.of hx
  rw [map_mul,map_mul,f.ab_i,one_mul,map_one] at ha
  have hb : b = false := by
    cases b
    · rfl
    · change Abelianization.of (u^1) * Abelianization.of (f.j p) = 1 at ha
      rw [pow_one] at ha
      have hp : Abelianization.of (f.j p)^9 = 1 := by rw [← map_pow,f.j9,map_one]
      have e := congrArg (fun x : Abelianization G => x^9) ha
      rw [mul_pow,hp,mul_one,one_pow] at e
      rw [map_pow] at h2
      rw [show 9 = 2*4+1 by rfl,pow_succ,pow_mul,h2,one_pow,one_mul] at e
      exact False.elim (hu e)
  subst b
  simp only [Bool.toNat_false,pow_zero,map_one,one_mul] at ha
  have hp := f.sep _ ha
  subst p
  simp only [Bool.toNat_false,pow_zero,map_one,mul_one] at hx
  have hq := f.inj (hx.trans f.i.map_one.symm)
  subst q
  rfl

end Frame

/-- Recover the cyclic part of all conjugations from the action of a single
rotating element. The conjugates of i and j must correspond to consecutive
axes modulo inner automorphisms. -/
theorem recoverAction (i : Q →* G) (inj : Function.Injective i)
    (derived : i.range = commutator G)
    (y : G) (action : ∀ q, y * i q * y⁻¹ = i (turn 1 q))
    (x : G) : ∃ (v : Q) (r : ZMod 3),
      ∀ q, x * i q * x⁻¹ = i (v * turn r q * v⁻¹) := by
  obtain ⟨h,hh⟩ : ∃ h, i h = ⁅x,y⁆ := by
    change ⁅x,y⁆ ∈ i.range
    rw [derived, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hxy : x * y = i h * (y*x) := by rw [hh, commutatorElement_def]; group
  obtain ⟨q,hq⟩ : ∃ q, i q = x * i (a 1) * x⁻¹ := by
    change x * i (a 1) * x⁻¹ ∈ i.range
    rw [derived]
    have hm : i (a 1) ∈ commutator G := derived.le ⟨a 1,rfl⟩
    exact Subgroup.Normal.conj_mem (inferInstance : (commutator G).Normal) _ hm x
  have hr : i (h * turn 1 q * h⁻¹) = x * i (xa 0) * x⁻¹ := by
    rw [map_mul, map_mul, map_inv, ← action, hq,
      show (xa 0 : Q) = turn 1 (a 1) by decide +kernel, ← action]
    calc
      _ = (i h * (y*x)) * i (a 1) * (i h * (y*x))⁻¹ := by group
      _ = _ := by rw [← hxy]; group
  have hne : q ≠ h * turn 1 q * h⁻¹ := by
    intro he
    have ne : (a 1 : Q) ≠ xa 0 := by decide +kernel
    exact ne (inj (mul_left_cancel (mul_right_cancel (hq.symm.trans ((congrArg i he).trans hr)))))
  have candidate : ∀ q h : Q, q ≠ h * turn 1 q * h⁻¹ →
      ∃ (v : Q) (r : ZMod 3), q = v * turn r (a 1) * v⁻¹ ∧
        h * turn 1 q * h⁻¹ = v * turn r (xa 0) * v⁻¹ := by decide +kernel
  obtain ⟨v,r,h1,h2⟩ := candidate _ _ hne
  refine ⟨v,r,?_⟩
  let A : Q →* G := (MulAut.conj x).toMonoidHom.comp i
  let T : Q →* Q := { toFun := turn r, map_one' := (show ∀ k, turn k 1 = 1 by decide +kernel) r,
                        map_mul' := turn_mul _ }
  let B : Q →* G := i.comp ((MulAut.conj v).toMonoidHom.comp T)
  have ai : A (a 1) = B (a 1) := hq.symm.trans (congrArg i h1)
  have aj : A (xa 0) = B (xa 0) := hr.symm.trans (congrArg i h2)
  intro z
  change A z = B z
  have words : ∀ w : Q, ∃ n : Fin 4,
      w = (a 1 : Q)^n.val ∨ w = xa 0 * (a 1 : Q)^n.val := by decide +kernel
  obtain ⟨n,hn|hn⟩ := words z
  · rw [hn,map_pow,map_pow,ai]
  · rw [hn,map_mul,map_mul,map_pow,map_pow,ai,aj]

/-- Recognition of the two possible central lifts once the rotating Sylow
3-subgroup and quaternion derived group have been identified. -/
theorem recognition [Fintype G] (n : Fintype.card G = 144)
    (i : Q →* G) (inj : Function.Injective i) (derived : i.range = commutator G)
    (j : P c →* G) (injP : Function.Injective j)
    (action : ∀ p q, j p * i q * (j p)⁻¹ = i (turn p.lo q)) :
    ∃ t : Bool, Nonempty (W c t ≃* G) := by
  let f : Frame G c := ⟨i,inj,derived,j,injP,action,
    recoverAction i inj derived (j ⟨1,0⟩) (action ⟨1,0⟩)⟩
  exact f.classify n

end TP144
