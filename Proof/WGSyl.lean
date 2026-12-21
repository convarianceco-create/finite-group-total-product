module

public import Proof.WGFrame
public import Mathlib.GroupTheory.Nilpotent

@[expose] public section

namespace TP144
open QuaternionGroup
open scoped commutatorElement
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {G : Type*} [Group G] [Finite G]


/-- No 16-element group has a derived subgroup of size 8. -/
theorem impossible16 (n : Nat.card G = 16) (h : Nat.card (commutator G) = 8) : False := by
  have p : IsPGroup 2 G := IsPGroup.of_card (n:=4) (n : Nat.card G = 2^4)
  let := p.isNilpotent
  have cyc : IsCyclic G := by
    by_contra hc
    obtain ⟨K,L,hne,hK,hL⟩ := p.not_isCyclic_iff_exists_ne_index_eq_prime.mp hc
    have eq (M : Subgroup G) (hm : M.index = 2) : commutator G = M := by
      let := Subgroup.normal_of_index_eq_two hm
      rw [Subgroup.index_eq_card] at hm
      let := isCyclic_of_prime_card hm
      have hp := M.card_mul_index
      rw [Subgroup.index_eq_card,hm,n] at hp
      exact Subgroup.eq_of_le_of_card_ge
        (Subgroup.Normal.quotient_commutative_iff_commutator_le.mp IsCyclic.isMulCommutative)
        (by omega)
    exact hne ((eq K hK).symm.trans (eq L hL))
  rw [commutator_eq_bot,Subgroup.card_bot] at h
  contradiction

omit [Finite G] in
theorem H_four (e : Q ≃* commutator G) (x : G) (h : x ∈ commutator G) : x^4=1 := by
  have hh : (⟨x,h⟩ : commutator G)^4=1 := by
    obtain ⟨q,hq⟩ := e.surjective ⟨x,h⟩
    rw [← hq,← map_pow,show q^4=1 from (show ∀ v : Q, v^4=1 by decide +kernel) q,map_one]
  exact congrArg Subtype.val hh

omit [Finite G] in
theorem p9_elem {S : Subgroup G} (ns : Nat.card S = 9)
    (p : G) (hp : p ∈ S) : p^9=1 := by
  have h := pow_card_eq_one' (x := (⟨p,hp⟩ : S))
  rw [ns] at h
  exact congrArg Subtype.val h

/-- If the Sylow 3-subgroup centralizes H, it lies in the center.
Quotienting it out would give a forbidden 2-group. -/
theorem acts (n : Nat.card G = 144) (e : Q ≃* commutator G)
    (S : Subgroup G) (ns : Nat.card S = 9) :
    ∃ p : S, ∃ q : commutator G, (p:G) * q.val ≠ q.val * (p:G) := by
  by_contra! bad
  have central : S ≤ Subgroup.center G := by
    intro p hp
    rw [Subgroup.mem_center_iff]
    intro x
    have hcomm : ⁅x,p⁆ ∈ commutator G := by
      rw [commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have h : Commute p ⁅x,p⁆ := bad ⟨p,hp⟩ ⟨_,hcomm⟩
    have hp9 := p9_elem ns p hp
    have he : (⁅x,p⁆ * p)^9=1 := by rw [commutatorElement_def,mul_assoc,inv_mul_cancel,mul_one,conj_pow,hp9,mul_one,mul_inv_cancel]
    rw [h.symm.mul_pow,hp9,mul_one,show 9 = 4*2+1 by rfl,pow_succ,pow_mul,
      H_four e _ hcomm,one_pow,one_mul] at he
    exact commutatorElement_eq_one_iff_mul_comm.mp he
  let := Subgroup.normal_of_le_center central
  have hn : Nat.card (G ⧸ S) = 16 := by
    have h := S.card_eq_card_quotient_mul_card_subgroup
    rw [n,ns] at h
    omega
  let π := QuotientGroup.mk' S
  let f := π.comp (commutator G).subtype
  have hi : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have h9 := p9_elem ns x.val ((QuotientGroup.eq_one_iff x.val).mp hx)
    rw [show 9 = 4*2+1 by rfl,pow_succ,pow_mul,H_four e _ x.property,one_pow,one_mul] at h9
    exact Subtype.ext h9
  have hrr : f.range = commutator (G ⧸ S) := by
    unfold f π
    rw [MonoidHom.range_comp,Subgroup.range_subtype,
      map_commutator_of_surjective (QuotientGroup.mk'_surjective S)]
  apply impossible16 hn
  rw [← hrr]
  change Nat.card (Set.range f) = _
  rw [← Nat.card_congr (Equiv.ofInjective _ hi),← Nat.card_congr e.toEquiv,
    Nat.card_eq_fintype_card,QuaternionGroup.card]

/-- Candidate map on the quaternion group from the images of i and j. -/
def subQ (i j : Q) : Q → Q
  | .a k => i ^ k.val
  | .xa k => j * i ^ k.val

theorem subQ_map (σ : MulAut Q) : subQ (σ (a 1)) (σ (xa 0)) = ⇑σ := by
  have wa : ∀ k : ZMod (2*2), (a 1 : Q)^k.val = a k := by decide +kernel
  have wx : ∀ k : ZMod (2*2), xa 0 * (a 1 : Q)^k.val = xa k := by decide +kernel
  funext x
  cases x with
  | a k => rw [subQ, ← map_pow, wa]
  | xa k => rw [subQ, ← map_pow, ← map_mul, wx]

/-- Only the two generator images are enumerated. -/
theorem candidate :
    ∀ i j : Q, let f := subQ i j
      (i ≠ a 1 ∨ j ≠ xa 0) →
      (∀ x y, f (x*y) = f x * f y) →
      (∀ x, f^[9] x = x) →
      ∃ s t : Q, let g := subQ s t
        (∀ x y, g (x*y) = g x * g y) ∧ (∀ x y, g x = g y → x=y) ∧
        (∀ x, f (g x) = g (rot x)) := by
  decide +kernel

theorem align (σ : MulAut Q) (hne : σ ≠ 1) (hpow : σ^9 = 1) :
    ∃ E : Q ≃* Q, ∀ x, σ (E x) = E (rot x) := by
  have hfix : ∀ x, (⇑σ)^[9] x = x := by
    intro x
    have aux (n : ℕ) : (⇑σ)^[n] x = (σ^n) x := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply',ih,pow_succ'];rfl
    rw [aux,hpow]
    rfl
  have hgen : σ (a 1) ≠ a 1 ∨ σ (xa 0) ≠ xa 0 := by
    by_contra! h
    apply hne
    apply DFunLike.coe_injective
    rw [← subQ_map σ,h.1,h.2]
    exact subQ_map 1
  have he := candidate (σ (a 1)) (σ (xa 0))
  dsimp only at he
  rw [subQ_map] at he
  obtain ⟨s,t,hg,hi,hrot⟩ := he hgen (map_mul σ) hfix
  let g : Q →ₙ* Q := ⟨subQ s t,hg⟩
  exact ⟨MulEquiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,rfl⟩),hrot⟩
section SylowCoordinates
variable {Y : Type*} [Group Y] [Finite Y] [IsMulCommutative Y]

omit [Finite Y] in
theorem kernel_witness (n : Nat.card Y = 9)
    (χ : Y →* MulAut Q) (p : Y) (hp : ∀ q, χ p q = rot q) :
    ∃ v : Y, v ≠ 1 ∧ χ v = 1 := by
  let f := fun y : Y => χ y (a 1)
  have hnot : ¬ Function.Injective f := by
    intro h
    have hle := Nat.card_le_card_of_injective f h
    rw [n,Nat.card_eq_fintype_card,QuaternionGroup.card] at hle
    contradiction
  simp only [Function.Injective] at hnot
  push Not at hnot
  obtain ⟨v,w,e,ne⟩ := hnot
  have hj (y : Y) : χ y (xa 0) = rot (f y) := by
    change χ y (rot (a 1)) = rot (χ y (a 1))
    rw [← hp, ← hp]
    change (χ y * χ p) _ = (χ p * χ y) _
    rw [← map_mul, ← map_mul, IsMulCommutative.is_comm.comm y p]
  have he : χ v = χ w := by
    apply DFunLike.coe_injective
    rw [← subQ_map (χ v),← subQ_map (χ w),hj,hj, e, show χ v (a 1) = _ from e]
  exact ⟨v*w⁻¹,fun h => ne (mul_inv_eq_one.mp h),by rw [map_mul,map_inv,he,mul_inv_cancel]⟩

omit [Finite Y] in
theorem chooseBasis (n : Nat.card Y = 9)
    (χ : Y →* MulAut Q) (p : Y) (hp : ∀ q, χ p q = rot q) :
    ∃ (c : Bool) (b : Y), b ≠ 1 ∧ b^3=1 ∧ χ b = 1 ∧ p^3 = if c then b else 1 := by
  have p9 (x : Y) : x ^ 9 = 1 := by rw [← n]; exact pow_card_eq_one'
  by_cases h : p^3 = 1
  · obtain ⟨v,hv,he⟩ := kernel_witness n χ p hp
    by_cases ht : v^3 = 1
    · exact ⟨false,v,hv,ht,he,h⟩
    · exact ⟨false,v^3,ht,by rw [← pow_mul];exact p9 v,by rw [map_pow,he,one_pow],h⟩
  · have he : χ (p^3) = 1 := by
      rw [map_pow,pow_succ',pow_succ',pow_one]
      apply MulEquiv.ext
      intro q
      change χ p (χ p (χ p q)) = q
      rw [hp,hp,hp,rot_three]
    exact ⟨true,p^3,h,by rw [← pow_mul];exact p9 p,he,rfl⟩

omit [Finite Y] [IsMulCommutative Y] in
theorem cube_reduction (x : Y) (hx : x^3=1) (a b : ZMod 3) :
    x^(a+b).val = x^a.val * x^b.val := by
  have h : ∀ a b : ZMod 3, a.val+b.val=(a+b).val+3*(carry true a b).val := by decide +kernel
  rw [← pow_add,h,pow_add,pow_mul,hx,one_pow,mul_one]

def basisMap (c : Bool) (p b : Y) (hb : b^3=1) (hs : p^3 = if c then b else 1) :
    P c →* Y where
  toFun y := p^y.lo.val * b^y.hi.val
  map_one' := by change p^0 * b^0 = 1; rw [pow_zero,pow_zero,mul_one]
  map_mul' x y := by
    change p^(x.lo+y.lo).val * b^(x.hi+y.hi+carry c x.lo y.lo).val = _
    have h : ∀ a b : ZMod 3, a.val+b.val=(a+b).val+3*(carry true a b).val := by decide +kernel
    have he : p^(x.lo+y.lo).val * b^(carry c x.lo y.lo).val = p^x.lo.val * p^y.lo.val := by
      rw [← pow_add,h,pow_add,pow_mul,hs]
      cases c
      · simp [carry]
      · rfl
    rw [cube_reduction _ hb,cube_reduction _ hb, IsMulCommutative.is_comm.comm _ (b^(carry c x.lo y.lo).val),
      ← mul_assoc,he]
    rw [mul_assoc, mul_assoc, ← mul_assoc (p^y.lo.val),
        IsMulCommutative.is_comm.comm (p^y.lo.val) (b^x.hi.val), mul_assoc]

omit [Finite Y] in
theorem mkBasis (n : Nat.card Y = 9)
    (χ : Y →* MulAut Q) (p : Y) (hp : ∀ q, χ p q = rot q) :
    ∃ (c : Bool) (j : P c →* Y), Function.Injective j ∧
      ∀ y q, χ (j y) q = turn y.lo q := by
  obtain ⟨c,b,hb,h3,hk,hs⟩ := chooseBasis n χ p hp
  let j := basisMap c p b h3 hs
  have tr : ∀ a : ZMod 3, a=0 ∨ a=1 ∨ a=2 := by decide +kernel
  have act (y : P c) (q : Q) : χ (j y) q = turn y.lo q := by
    change χ (p^y.lo.val * b^y.hi.val) q = _
    rw [map_mul,map_pow,map_pow,hk,one_pow,mul_one]
    rcases tr y.lo with h|h|h <;> rw [h]
    · change ((χ p)^0) q = _
      rw [pow_zero,turn_zero]; rfl
    · change ((χ p)^1) q = _
      rw [pow_one,hp];rfl
    · change ((χ p)^2) q = _
      rw [sq,MulAut.mul_apply,hp,hp];rfl
  refine ⟨c,j,?_,act⟩
  rw [injective_iff_map_eq_one]
  rintro ⟨a,k⟩ he
  have ha : a = 0 := by
    have hf : turn a (QuaternionGroup.a 1) = QuaternionGroup.a 1 :=
      (act ⟨a,k⟩ (QuaternionGroup.a 1)).symm.trans (by rw [he,map_one]; rfl)
    exact (show ∀ t, turn t (QuaternionGroup.a 1) = QuaternionGroup.a 1 → t=0 by decide +kernel) a hf
  subst a
  change p^0 * b^k.val = 1 at he
  rw [pow_zero,one_mul] at he
  rcases tr k with h|h|h <;> subst k
  · rfl
  · exact False.elim (hb ((pow_one b).symm.trans he))
  · change b^2 = 1 at he
    rw [show 3=2+1 by rfl,pow_succ,he,one_mul] at h3
    exact False.elim (hb h3)

end SylowCoordinates

omit [Finite G] in
/-- A Sylow 3-subgroup acts on the quaternion derived group by third-turns
after an appropriate change of quaternion and Sylow coordinates. -/
theorem classify144 [Fintype G] (hn : Fintype.card G = 144)
    (e : Q ≃* commutator G) :
    ∃ c t : Bool, Nonempty (W c t ≃* G) := by
  have n : Nat.card G = 144 := by rw [Nat.card_eq_fintype_card,hn]
  let T : Sylow 3 G := Classical.choice inferInstance
  let S := (T : Subgroup G)
  have ns : Nat.card S = 9 := by
    change Nat.card T = 9
    rw [T.card_eq_multiplicity,n]
    decide +kernel
  let hc : IsMulCommutative S := IsPGroup.isMulCommutative_of_card_eq_prime_sq
    (p:=3) ns
  obtain ⟨p,q,hpq⟩ := acts n e S ns
  let ρ : S →* MulAut (commutator G) := MulAut.conjNormal.comp S.subtype
  have hp : ρ p ≠ 1 := by
    intro h
    apply hpq
    rw [← mul_inv_eq_iff_eq_mul]
    change ((ρ p q : commutator G) : G) = _
    rw [h]
    rfl
  let F := MulAut.congr e.symm
  obtain ⟨E,he⟩ := align (F (ρ p))
    (fun h => hp (F.injective (h.trans F.map_one.symm)))
    (by rw [← map_pow,← map_pow,show p^9=1 from ns ▸ pow_card_eq_one' (x:=p), map_one,map_one])
  let d := E.trans e
  let χ := (MulAut.congr d.symm).toMonoidHom.comp ρ
  have hrot (x : Q) : χ p x = rot x := by
    change E.symm (e.symm (ρ p (e (E x)))) = rot x
    exact (E.symm_apply_eq).mpr (he x)
  obtain ⟨c,j,hinj,hact⟩ := mkBasis ns χ p hrot
  let i := (commutator G).subtype.comp d.toMonoidHom
  have hr : i.range = commutator G := by
    unfold i
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top_of_surjective _ d.surjective,
        ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  refine ⟨c,recognition hn i (Subtype.val_injective.comp d.injective) hr
    (S.subtype.comp j) (Subtype.val_injective.comp hinj) ?_⟩
  intro y x
  change ((ρ (j y) (d x) : commutator G) : G) = (d (turn y.lo x)).val
  exact congrArg Subtype.val (d.symm_apply_eq.mp (hact y x))


omit [Finite G] in
/-- Purely group-theoretic classification. No character or projective-image
assumptions are needed once the derived group is known to be quaternion. -/
theorem classify_iff [Fintype G] :
    (Fintype.card G = 144 ∧ Nonempty (Q ≃* commutator G)) ↔
      ∃ c t : Bool, Nonempty (W c t ≃* G) := by
  constructor
  · rintro ⟨hn,⟨e⟩⟩
    exact classify144 hn e
  rintro ⟨c,t,⟨f⟩⟩
  have h : (commutator (W c t)).map f.toMonoidHom = commutator G :=
    map_commutator_of_surjective f.surjective
  exact ⟨(Fintype.card_congr f.symm.toEquiv).trans (card c t),
    ⟨(derivedEquiv c t).trans ((f.subgroupMap _).trans (MulEquiv.subgroupCongr h))⟩⟩

end TP144
