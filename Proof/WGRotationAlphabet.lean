module

public import Proof.WGRotationQuaternionAction
public import Mathlib.GroupTheory.Coset.Basic

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The conjugation action has exactly the twelve rotation labels, with equal fibers. -/

namespace TP144.Rot

private def labelMul (l m : Labels) : Labels :=
  (l.1 * turn l.2 m.1, l.2+m.2)

private theorem labelAction_mul : ∀ l m : Labels, ∀ x : Q,
    labelAction (labelMul l m) x = labelAction l (labelAction m x) := by
  decide +kernel

private theorem labelAction_rep : ∀ l : Labels, ∀ x : Q,
    labelAction (rep (toSym l)) x = labelAction l x := by decide +kernel

private theorem labelAction_injective : ∀ s t : Symbol,
    (∀ x : Q, labelAction (rep s) x = labelAction (rep t) x) → s=t := by decide +kernel

private theorem rotZ_rep : ∀ l : Labels, ∀ i j : Fin 3,
    rotEntry (rep (toSym l)) i j = rotEntry l i j := by decide +kernel

private theorem T_rep (l : Labels) : T (rep (toSym l)) = T l := by
  have hr : rotZ (rep (toSym l)) = rotZ l := Matrix.ext (rotZ_rep l)
  simp only [T, hr]

variable {G : Type*} [Group G]

private def realized (e : Q ≃* commutator G) (g : G) (l : Labels) : Prop :=
  ∀ x : Q, quaternionAction e g x = labelAction l x

private theorem realized_mul (e : Q ≃* commutator G) {g h : G} {l m : Labels}
    (hg : realized e g l) (hh : realized e h m) : realized e (g*h) (labelMul l m) := by
  intro x
  rw [map_mul]
  change quaternionAction e g (quaternionAction e h x) = _
  rw [hg, hh, labelAction_mul]

private theorem realized_inner (e : Q ≃* commutator G) (x : Q) : realized e (e x : G) (x,0) := by
  intro u
  rw [quaternionAction_inner, labelAction, turn_zero]

private theorem action_first_turn (e : Q ≃* commutator G) :
    ∃ g : G, realized e g (1,1) := by
  obtain ⟨g,hg⟩ : ∃ g : G,
      unsigned (quaternionAction e g (QuaternionGroup.a 1)) ≠ unsigned (QuaternionGroup.a 1) := by
    have h := no_fixed_axis e (QuaternionGroup.a 1) (by decide)
    push Not at h
    exact h
  obtain ⟨s, hs⟩ := quaternionAction_has_label e g
  change realized e g (rep s) at hs
  have hne : (rep s).2 ≠ 0 := by
    intro he
    apply hg
    rw [show ∀ x, quaternionAction e g x = labelAction (rep s) x from hs,
      labelAction, he, turn_zero, unsigned_inner]
  have h : ∃ g : G, ∃ q : Q, realized e g (q,1) := by
    have hv : (rep s).2 = 1 ∨ (rep s).2 = 2 :=
      (show ∀ k : ZMod 3, k ≠ 0 → k = 1 ∨ k = 2 by decide) _ hne
    rcases hv with hv | hv
    · refine ⟨g, (rep s).1, ?_⟩
      simpa only [← hv, Prod.mk.eta] using hs
    · refine ⟨g*g, (labelMul (rep s) (rep s)).1, ?_⟩
      have hm := realized_mul e hs hs
      have hl : (labelMul (rep s) (rep s)).2 = 1 := by
        change (rep s).2 + (rep s).2 = 1
        rw [hv]
        decide
      simpa only [← hl, Prod.mk.eta] using hm
  obtain ⟨g,q,hq⟩ := h
  refine ⟨(e q⁻¹ : G)*g, ?_⟩
  have he : labelMul (q⁻¹,0) (q,1) = (1,1) := by simp [labelMul, turn_zero]
  rw [← he]
  exact realized_mul e (realized_inner e q⁻¹) hq

private theorem every_label_realized (e : Q ≃* commutator G) (l : Labels) :
    ∃ g : G, realized e g l := by
  obtain ⟨g,hg⟩ := action_first_turn e
  have ht (k : ZMod 3) : ∃ g : G, realized e g (1,k) := by
    rcases (show ∀ k : ZMod 3, k = 0 ∨ k = 1 ∨ k = 2 by decide) k with rfl | rfl | rfl
    · exact ⟨_, realized_inner e 1⟩
    · exact ⟨g, hg⟩
    · exact ⟨g*g, (show labelMul (1,1) (1,1) = (1,2) by decide) ▸ realized_mul e hg hg⟩
  obtain ⟨h, hh⟩ := ht l.2
  have he : labelMul (l.1,0) (1,l.2) = l := by simp [labelMul, turn_zero]
  have hp := realized_mul e (realized_inner e l.1) hh
  rw [he] at hp
  exact ⟨_, hp⟩

private noncomputable def symbolOf (e : Q ≃* commutator G) (g : G) : Symbol :=
  (quaternionAction_has_label e g).choose

private theorem realized_symbolOf (e : Q ≃* commutator G) (g : G) :
    realized e g (rep (symbolOf e g)) := (quaternionAction_has_label e g).choose_spec

private theorem symbolOf_eq {e : Q ≃* commutator G} {g : G} {l : Labels}
    (h : realized e g l) : symbolOf e g = toSym l :=
  labelAction_injective _ _ fun x =>
    ((realized_symbolOf e g x).symm.trans (h x)).trans (labelAction_rep l x).symm

/-- The rotation matrices of the quaternion conjugation action. -/
noncomputable def quaternionRotation (e : Q ≃* commutator G) :
    G →* Matrix (Fin 3) (Fin 3) ℂ where
  toFun g := T (rep (symbolOf e g))
  map_one' := by
    have h : realized e 1 (1,0) := by
      have he := realized_inner e 1
      rw [map_one e] at he
      exact he
    change T (rep (symbolOf e 1)) = 1
    rw [symbolOf_eq h, T_rep, T_one]
  map_mul' g h := by
    have hp := realized_mul e (realized_symbolOf e g) (realized_symbolOf e h)
    change T (rep (symbolOf e (g*h))) = T (rep (symbolOf e g)) * T (rep (symbolOf e h))
    rw [symbolOf_eq hp, T_rep]
    exact T_mul _ _

theorem quaternionRotation_inner (e : Q ≃* commutator G) (q : Q) :
    quaternionRotation e (e q : G) = T (q,0) := by
  change T (rep (symbolOf e (e q : G))) = _
  rw [symbolOf_eq (realized_inner e q), T_rep]

theorem quaternionRotation_uniform [Fintype G] [DecidableEq G] (e : Q ≃* commutator G) :
    ∃ (f : G → Symbol) (q : ℕ), (∀ g, quaternionRotation e g = T (rep (f g))) ∧
      ∀ s : Symbol, Fintype.card {g // f g = s} = q := by
  classical
  let f := symbolOf e
  refine ⟨f, Fintype.card {g // f g = f 1}, fun _ => rfl, fun s => ?_⟩
  obtain ⟨gs, hs⟩ := every_label_realized e (rep s)
  have hsym : f gs = s := (symbolOf_eq hs).trans ((show ∀ s : Symbol, toSym (rep s) = s by decide) s)
  have hpred (a g : G) : f g = f a ↔ quaternionAction e g = quaternionAction e a := by
    constructor
    · intro h
      apply DFunLike.ext
      intro x
      exact (realized_symbolOf e g x).trans (((congrArg (fun t => labelAction (rep t) x) h)).trans
        (realized_symbolOf e a x).symm)
    · intro h
      apply labelAction_injective
      intro x
      exact (realized_symbolOf e g x).symm.trans ((congrArg (fun a : MulAut Q => a x) h).trans
        (realized_symbolOf e a x))
  rw [← hsym]
  exact Fintype.card_congr ((Equiv.subtypeEquivRight (hpred gs)).trans
    (((quaternionAction e).fiberEquiv gs 1).trans (Equiv.subtypeEquivRight (hpred 1)).symm))

/-- A rotation label identifies the quaternion automorphism, including both signs. -/
theorem quaternionRotation_action (e : Q ≃* commutator G) (g : G) (s : Symbol)
    (h : quaternionRotation e g = T (rep s)) (x : Q) :
    quaternionAction e g x = labelAction (rep s) x := by
  have hi : ∀ s t : Symbol, (∀ i j : Fin 3, rotEntry (rep s) i j = rotEntry (rep t) i j) → s = t := by
    decide +kernel
  have he : symbolOf e g = s := by
    apply hi
    intro i j
    have hw := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i j) h
    change (rotEntry (rep (symbolOf e g)) i j : ℂ) = (rotEntry (rep s) i j : ℂ) at hw
    exact_mod_cast hw
  rw [← he]
  exact realized_symbolOf e g x

end TP144.Rot

#print axioms TP144.Rot.quaternionRotation_inner
#print axioms TP144.Rot.quaternionRotation_uniform

#print axioms TP144.Rot.quaternionRotation_action
