module

public import Proof.WGSpinQuaternionBias

@[expose] public section

/-! The quaternion spin formula can be applied to the faithful representation image. -/
noncomputable section
open TotalProduct QuaternionGroup Finset

namespace TP144.Qu

private theorem card_comp_fiber {G K A : Type*} [Group G] [Group K] [Fintype G] [Fintype K]
    [DecidableEq G] [DecidableEq K] [DecidableEq A] (p : G →* K) (hp : Function.Surjective p)
    (f : K → A) (s : A) :
    Fintype.card {g // (f ∘ p) g = s} = Fintype.card {k // f k = s} * Fintype.card p.ker := by
  classical
  let V := {g // (f ∘ p) g = s}
  let W := {k // f k = s}
  let π : V → W := fun g => ⟨p g.val, g.property⟩
  have hc (k : W) : Fintype.card {g // π g = k} = Fintype.card p.ker := by
    let e : {g : V // π g = k} ≃ {g : G // p g = k.val} :=
      { toFun := fun g => ⟨g.val.val, congrArg Subtype.val g.property⟩
        invFun := fun g => ⟨⟨g.val, by change f (p g.val) = s; rw [g.property]; exact k.property⟩, Subtype.ext g.property⟩
        left_inv := fun g => rfl
        right_inv := fun g => rfl }
    exact Fintype.card_congr (e.trans (MonoidHom.fiberEquivKerOfSurjective hp k.val))
  change Fintype.card V = Fintype.card W * _
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv π), Fintype.card_sigma]
  simp only [hc, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]

private theorem square_neg_one_image {K : Type*} [Group K] (X : Irrep K)
    (e : Q ≃* commutator K) (hinj : Function.Injective X.ρ) :
    X.ρ (e (a 2) : K) = -1 := by
  let C := commutator K
  let c := e (a 2)
  have hc : c*c = 1 := by rw [← map_mul e, show (a 2 : Q) * a 2 = 1 by decide, map_one]
  have hn : c ≠ 1 := fun h => (by decide : (a 2 : Q) ≠ 1) (e.injective (h.trans e.map_one.symm))
  have hcentral : (c : K) ∈ Subgroup.center K := by
    rw [Subgroup.mem_center_iff]
    intro k
    let f : MulAut C := MulAut.conjNormal k
    have hq : e.symm (f c) * e.symm (f c) = 1 := by rw [← map_mul, ← map_mul, hc, map_one, map_one]
    have hne : e.symm (f c) ≠ 1 := fun he =>
      hn (f.injective ((e.symm.injective (he.trans e.symm.map_one.symm)).trans f.map_one.symm))
    have huniq : ∀ x : Q, x*x = 1 → x ≠ 1 → x = a 2 := by decide +kernel
    have he : f c = c := by
      have h := congrArg e (huniq _ hq hne)
      simpa only [e.apply_symm_apply] using h
    have hconj : k * (c : K) * k⁻¹ = c := congrArg Subtype.val he
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using congrArg (fun x => x*k) hconj
  obtain ⟨z,hz⟩ := X.scalar_of_commutes (A := X.ρ (c : K)) fun k =>
    (show Commute (c : K) k from (Subgroup.mem_center_iff.mp hcentral k).symm).map X.ρ
  have hs : X.ρ (c : K) * X.ρ (c : K) = 1 := by
    rw [← map_mul, show (c : K) * c = 1 from congrArg Subtype.val hc, map_one]
  have hscalar : (z*z) • (1 : Module.End ℂ X.V) = 1 := by
    rwa [hz, smul_mul_smul_comm, one_mul] at hs
  obtain ⟨v,hv⟩ := exists_ne (0 : X.V)
  have hzz : z*z = 1 := by
    apply smul_left_injective ℂ hv
    simpa using congrArg (fun f : Module.End ℂ X.V => f v) hscalar
  rcases mul_self_eq_one_iff.mp hzz with h | h
  · have h1 : X.ρ (c : K) = X.ρ 1 := by rw [hz,h,one_smul,map_one]
    exact (hn (Subtype.ext (hinj h1))).elim
  · simpa [h, c] using hz

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem norm_bias_eq_spin_answer_of_image_quaternion (X : Irrep G) (hd : X.d = 2)
    (h : Nonempty (Q ≃* commutator X.ρ.toHomUnits.range)) :
    ∃ q : ℕ, Fintype.card G = 12*q ∧
      ‖X.bias‖ = ((Four.answer q).natAbs : ℝ) / ((2 : ℝ)^(12*q) * (2*(12*q).factorial)) := by
  classical
  let K := X.ρ.toHomUnits.range
  let p := X.ρ.toHomUnits.rangeRestrict
  have hp : Function.Surjective p := X.ρ.toHomUnits.rangeRestrict_surjective
  have : Finite K := Finite.of_surjective p hp
  let : Fintype K := Fintype.ofFinite K
  let σ : Representation ℂ K X.V := (Units.coeHom (Module.End ℂ X.V)).comp K.subtype
  have hσ (g : G) : σ (p g) = X.ρ g := rfl
  have hinj : Function.Injective σ := fun _ _ he => Subtype.ext (Units.val_injective he)
  have : Nontrivial (Subrepresentation σ) :=
    nontrivial_of_ne ⊥ ⊤ fun h =>
      (bot_ne_top : (⊥ : Submodule ℂ X.V) ≠ ⊤) (congrArg Subrepresentation.toSubmodule h)
  have hI : Representation.IsIrreducible σ := by
    constructor
    intro U
    let T : Subrepresentation X.ρ := ⟨U.toSubmodule, fun g v hv =>
      hσ g ▸ U.apply_mem_toSubmodule (p g) hv⟩
    rcases eq_bot_or_eq_top T with ht | ht
    · exact Or.inl (Subrepresentation.toSubmodule_injective
        (congrArg (fun T : Subrepresentation X.ρ => T.toSubmodule) ht))
    · exact Or.inr (Subrepresentation.toSubmodule_injective
        (congrArg (fun T : Subrepresentation X.ρ => T.toSubmodule) ht))
  let Y : Irrep K := {V := X.V, ρ := σ, irr := hI}
  obtain ⟨e⟩ := h
  have he : Y.ρ (e (a 2) : K) = -1 := square_neg_one_image Y e hinj
  obtain ⟨b,q,f,z,hz,hr,hcard⟩ := spin_alphabet_of_derived_frame Y hd e he
  have hcard' (s : Symbol) : Fintype.card {g // (f ∘ p) g = s} = q * Fintype.card p.ker := by
    rw [card_comp_fiber p hp f s, hcard]
  refine ⟨q * Fintype.card p.ker, norm_bias_eq_spin_answer_of_alphabet X hd b _ (f ∘ p) (z ∘ p)
    (fun g => hz (p g)) (fun g => ?_) hcard'⟩
  exact hr (p g)

end TP144.Qu

#print axioms TP144.Qu.norm_bias_eq_spin_answer_of_image_quaternion
