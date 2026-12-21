module

public import Proof.WGSyl
public import Proof.Rotation
public import Proof.WGSign

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Quaternion conjugation has cyclic action on the three pairs of axes. -/

namespace TP144.Rot
open QuaternionGroup
open scoped commutatorElement
set_option maxRecDepth 8192
set_option synthInstance.maxSize 128

private abbrev γ : Q := a 2
private abbrev α : Q := a 1
private abbrev β : Q := xa 0

/-- The quaternion automorphism represented by a rotation label. -/
def labelAction (l : Labels) (x : Q) : Q :=
  l.1 * turn l.2 x * l.1⁻¹

private theorem axis_pair : ∀ x y : Q, x*x = γ → unsigned x = unsigned y →
    y = x ∨ y = γ*x := by decide +kernel

private def hasRotationLabel (i j : Q) : Prop :=
  ∃ s : Symbol, ∀ x : Q, subQ i j x = labelAction (rep s) x

private instance (i j : Q) : Decidable (hasRotationLabel i j) := by
  unfold hasRotationLabel
  infer_instance

private def fixesCommutingAxis (i j u : Q) : Prop :=
  ∀ k l : Q, k*k = γ → l*l = γ → unsigned k ≠ unsigned l →
    (∀ x : Q, unsigned (subQ i j (subQ k l x)) =
      unsigned (subQ k l (subQ i j x))) →
    unsigned (subQ k l u) = unsigned u

private instance (i j u : Q) : Decidable (fixesCommutingAxis i j u) := by
  unfold fixesCommutingAxis
  infer_instance

set_option maxHeartbeats 6000000 in
private theorem outer_axis_test :
    ∀ i j : Q, i*i = γ → j*j = γ → unsigned i ≠ unsigned j →
      hasRotationLabel i j ∨ (∃ u : Q, u*u = γ ∧ fixesCommutingAxis i j u) := by
  decide +kernel

private theorem unique_involution : ∀ x : Q, x*x = 1 → x ≠ 1 → x = γ := by decide +kernel

private theorem minus_changes_axis : ∀ u : Q, u*u = γ →
    ∃ x : Q, x*u*x⁻¹ = γ*u := by decide +kernel

private theorem axis_signs : ∀ u : Q, u*u = γ →
    neg u ≠ neg (γ*u) ∧ γ*(γ*u) = u := by decide +kernel

private def axisSignCharacter (u x : Q) : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd (if x = u then 0 else 1)

variable {G : Type*} [Group G]

def quaternionAction (e : Q ≃* commutator G) : G →* MulAut Q :=
  (MulAut.congr e.symm).toMonoidHom.comp MulAut.conjNormal

theorem quaternionAction_inner (e : Q ≃* commutator G) (q x : Q) :
    quaternionAction e (e q : G) x = q*x*q⁻¹ := by
  apply e.injective
  apply Subtype.val_injective
  change ((e (e.symm (MulAut.conjNormal (e q : G) (e x)))) : G) = _
  simp

private theorem action_fixes_central (e : Q ≃* commutator G) (g : G) :
    quaternionAction e g γ = γ := by
  apply unique_involution
  · rw [← map_mul, show γ*γ = 1 by decide, map_one]
  · intro h
    apply (show γ ≠ 1 by decide)
    exact (quaternionAction e g).injective (h.trans (map_one _).symm)

private theorem action_generators (e : Q ≃* commutator G) (g : G) :
    let i := quaternionAction e g α
    let j := quaternionAction e g β
    i*i = γ ∧ j*j = γ ∧ unsigned i ≠ unsigned j := by
  intro i j
  have hi : i*i = γ := by
    dsimp only [i]
    rw [← map_mul, show α*α = γ by decide, action_fixes_central]
  have hj : j*j = γ := by
    dsimp only [j]
    rw [← map_mul, show β*β = γ by decide, action_fixes_central]
  refine ⟨hi, hj, fun h => ?_⟩
  rcases axis_pair i j hi h with h' | h'
  · exact (show β ≠ α by decide) ((quaternionAction e g).injective h')
  · have hh : quaternionAction e g β = quaternionAction e g (γ*α) := by
      simpa only [map_mul, action_fixes_central] using h'
    exact (show β ≠ γ*α by decide) ((quaternionAction e g).injective hh)

theorem unsigned_inner : ∀ q x : Q, unsigned (q*x*q⁻¹) = unsigned x := by
  decide +kernel

private theorem actions_commute_on_axes (e : Q ≃* commutator G) (g h : G) (x : Q) :
    unsigned (quaternionAction e g (quaternionAction e h x)) =
      unsigned (quaternionAction e h (quaternionAction e g x)) := by
  have hm : ⁅g,h⁆ ∈ commutator G := by
    rw [commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  let q := e.symm ⟨⁅g,h⁆, hm⟩
  have hq : (e q : G) = ⁅g,h⁆ := congrArg Subtype.val (e.apply_symm_apply ⟨_,hm⟩)
  have he : (e q : G) * (h*g) = g*h := by simp [hq, commutatorElement_def, mul_assoc]
  have hmul (a b : G) (u : Q) :
      quaternionAction e (a*b) u = quaternionAction e a (quaternionAction e b u) := by
    rw [map_mul]
    rfl
  rw [← hmul, ← hmul, ← he, hmul, quaternionAction_inner, unsigned_inner]

private theorem sign_multiplicative : ∀ u x y : Q, u*u = γ →
    (x = u ∨ x = γ*u) → (y = u ∨ y = γ*u) →
    axisSignCharacter u (if y = u then x else γ*x) =
      axisSignCharacter u x * axisSignCharacter u y := by
  decide +kernel

theorem no_fixed_axis (e : Q ≃* commutator G) (u : Q) (hu : u*u = γ) :
    ¬ ∀ g : G, unsigned (quaternionAction e g u) = unsigned u := by
  intro h
  have hs (g : G) : quaternionAction e g u = u ∨ quaternionAction e g u = γ*u :=
    axis_pair u _ hu (h g).symm
  let f : G →* Multiplicative (ZMod 2) :=
    { toFun := fun g => axisSignCharacter u (quaternionAction e g u)
      map_one' := by simp [axisSignCharacter]
      map_mul' := by
        intro g h
        have he : quaternionAction e (g*h) u =
            if quaternionAction e h u = u then quaternionAction e g u
            else γ * quaternionAction e g u := by
          rw [map_mul]
          change quaternionAction e g (quaternionAction e h u) = _
          split_ifs with he
          · rw [he]
          · rw [(hs h).resolve_left he, map_mul, action_fixes_central]
        change axisSignCharacter u (quaternionAction e (g*h) u) = _
        rw [he]
        exact sign_multiplicative u _ _ hu (hs g) (hs h) }
  have hf : commutator G ≤ f.ker := by
    rw [commutator_def]
    apply Subgroup.commutator_le.mpr
    intro g _ h _
    change f ⁅g,h⁆ = 1
    simpa only [map_commutatorElement] using
      (commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm (f g) (f h)))
  obtain ⟨x, hx⟩ := minus_changes_axis u hu
  have hne : γ*u ≠ u := by
    intro he
    exact (axis_signs u hu).1 (congrArg neg he).symm
  have hz := hf (e x).property
  change axisSignCharacter u (quaternionAction e (e x : G) u) = 1 at hz
  rw [quaternionAction_inner, hx] at hz
  simp only [axisSignCharacter, ite_eq_right hne] at hz
  exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) hz

theorem quaternionAction_has_label (e : Q ≃* commutator G) (g : G) :
    ∃ s : Symbol, ∀ x : Q, quaternionAction e g x = labelAction (rep s) x := by
  let A := quaternionAction e g
  obtain ⟨hi,hj,hij⟩ := action_generators e g
  rcases outer_axis_test (A α) (A β) hi hj hij with h | ⟨u,hu,h⟩
  · unfold hasRotationLabel at h
    simpa only [subQ_map] using h
  · exfalso
    apply no_fixed_axis e u hu
    intro k
    obtain ⟨hi',hj',hij'⟩ := action_generators e k
    unfold fixesCommutingAxis at h
    have he := h ((quaternionAction e k) α) ((quaternionAction e k) β) hi' hj' hij'
    simp only [subQ_map] at he
    exact he (actions_commute_on_axes e g k)

end TP144.Rot

#print axioms TP144.Rot.quaternionAction_inner
#print axioms TP144.Rot.quaternionAction_has_label
