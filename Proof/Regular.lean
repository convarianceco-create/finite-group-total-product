module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.GroupTheory.Abelianization.Defs

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
/-!
# Irreducible expansion of the regular delta, with repeated constituents

A decomposition by Maschke splitting, using a finite index type rather than
choosing representatives for equivalence classes. Each summand is an actual
irreducible representation. Its trace enters once per copy.
-/
noncomputable section
namespace TotalProduct
open Representation
universe u

structure Irrep (G : Type u) [Group G] where
  V : Type u
  [add : AddCommGroup V]
  [mod : Module ℂ V]
  [fd : FiniteDimensional ℂ V]
  [nz : Nontrivial V]
  ρ : Representation ℂ G V
  [irr : Representation.IsIrreducible ρ]

attribute [instance] Irrep.add Irrep.mod Irrep.fd Irrep.nz Irrep.irr

variable {G : Type u} [Group G]

def Irrep.χ (R : Irrep G) : G → ℂ := R.ρ.character
def Irrep.d (R : Irrep G) : ℕ := Module.finrank ℂ R.V
theorem Irrep.d_pos (R : Irrep G) : 0 < R.d := Module.finrank_pos
@[simp] theorem Irrep.χ_one (R : Irrep G) : R.χ 1 = (R.d : ℂ) := R.ρ.char_one

private def reg (G : Type u) [Group G] : Representation ℂ G (G → ℂ) where
  toFun g := {
    toFun := fun f x => f (g⁻¹ * x)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  map_one' := by ext f x; change f ((1 : G)⁻¹ * x) = f x; simp
  map_mul' := by
    intro g h
    ext f x
    change f ((g*h)⁻¹ * x) = f (h⁻¹ * (g⁻¹ * x))
    simp [mul_assoc]

private theorem reg_char [Fintype G] [DecidableEq G] (g : G) :
    (reg G).character g = if g=1 then (Fintype.card G : ℂ) else 0 := by
  by_cases h : g = 1
  · simp [h]
  rw [ite_eq_right h, Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ G),
    Matrix.trace]
  apply Finset.sum_eq_zero
  intro x _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
  change (Pi.single x 1 : G → ℂ) (g⁻¹ * x) = 0
  apply Pi.single_eq_of_ne
  intro eq
  exact h (inv_eq_one.mp (mul_right_cancel (eq.trans (one_mul x).symm)))

private theorem split_char {V : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ G V} {P Q : Subrepresentation ρ}
    (h : IsCompl P Q) (g : G) :
    ρ.character g = P.toRepresentation.character g + Q.toRepresentation.character g := by
  have h' : IsCompl P.toSubmodule Q.toSubmodule :=
    ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule h.inf_eq_bot),
      codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule h.sup_eq_top)⟩
  let e := Submodule.prodEquivOfIsCompl _ _ h'
  let F := (P.toRepresentation g).prodMap (Q.toRepresentation g)
  have he : e.conj F = ρ g := by
    apply LinearMap.ext
    intro y
    obtain ⟨⟨p,q⟩,rfl⟩ := e.surjective y
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    change e (F (e.symm (e (p,q)))) = _
    rw [LinearEquiv.symm_apply_apply]
    exact (map_add (ρ g) (p:V) (q:V)).symm
  unfold Representation.character
  rw [← he, LinearMap.trace_conj']
  exact LinearMap.trace_prodMap' _ _

/-- Every nonzero complex representation of a finite group has an irreducible
character decomposition, with repetitions. -/
theorem char_decomp [Fintype G] (n : ℕ) :
    ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V],
      Module.finrank ℂ V = n → ∀ ρ : Representation ℂ G V,
        ∃ (ι : Type) (_ : Fintype ι) (R : ι → Irrep G),
          ∀ g : G, (∑ i, (R i).χ g) = ρ.character g := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ _ hn ρ
    by_cases hs : ρ.IsIrreducible
    · exact ⟨Unit, inferInstance, fun _ => {V := V, ρ := ρ}, fun g => by simp [Irrep.χ]⟩
    have hnz : Nontrivial (Subrepresentation ρ) := by
      refine ⟨⊥, ⊤, fun he => ?_⟩
      exact (bot_ne_top : (⊥ : Submodule ℂ V) ≠ ⊤)
        (congrArg Subrepresentation.toSubmodule he)
    have hp : ∃ P : Subrepresentation ρ, P ≠ ⊥ ∧ P ≠ ⊤ := by
      by_contra! he
      exact hs ⟨fun P => or_iff_not_imp_left.mpr (he P)⟩
    obtain ⟨P, pb, pt⟩ := hp
    have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    obtain ⟨Q, hPQ⟩ := exists_isCompl P
    have qb : Q ≠ ⊥ := fun h => pt (eq_top_of_isCompl_bot (h ▸ hPQ))
    have qt : Q ≠ ⊤ := fun h => pb (eq_bot_of_isCompl_top (h ▸ hPQ))
    have step (U : Subrepresentation ρ) (ub : U ≠ ⊥) (ut : U ≠ ⊤) :
        ∃ (ι : Type) (_ : Fintype ι) (R : ι → Irrep G),
          ∀ g : G, (∑ i, (R i).χ g) = U.toRepresentation.character g := by
      have ub' : U.toSubmodule ≠ ⊥ := fun h => ub (Subrepresentation.toSubmodule_injective h)
      have ut' : U.toSubmodule ≠ ⊤ := fun h => ut (Subrepresentation.toSubmodule_injective h)
      have : Nontrivial U.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr ub'
      exact ih _ ((Submodule.finrank_lt ut').trans_eq hn) _ rfl U.toRepresentation
    obtain ⟨ι, fι, R, hr⟩ := step P pb pt
    obtain ⟨κ, fκ, S, hs⟩ := step Q qb qt
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim R S, ?_⟩
    intro g
    rw [Fintype.sum_sum_type]
    exact (congrArg₂ (· + ·) (hr g) (hs g)).trans (split_char hPQ g).symm

theorem regular_decomp (G : Type u) [Group G] [Fintype G] [DecidableEq G] :
    ∃ (ι : Type) (_ : Fintype ι) (R : ι → Irrep G),
      (∑ i, (R i).d) = Fintype.card G ∧
      ∀ g : G, (∑ i, (R i).χ g) = if g=1 then (Fintype.card G : ℂ) else 0 := by
  obtain ⟨ι, fι, R, h⟩ := char_decomp _ _ rfl (reg G)
  refine ⟨ι, fι, R, ?_, fun g => (h g).trans (reg_char g)⟩
  have e := (h 1).trans (reg_char (1:G))
  simp only [Irrep.χ_one, ite_true] at e
  exact_mod_cast e

namespace Irrep

/-- A one-dimensional constituent is trivial on the derived subgroup. -/
theorem commutator_acts_trivially (R : Irrep G) (hd : R.d = 1) (k : commutator G) :
    R.ρ (k : G) = 1 := by
  have hc (x y : G) : R.ρ x * R.ρ y = R.ρ y * R.ρ x := by
    obtain ⟨a,ha,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hd (R.ρ x)
    apply LinearMap.ext
    intro v
    simp [Module.End.mul_apply, ha]
  have hh : commutator G ≤ R.ρ.ker := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x,y,rfl⟩
    change R.ρ (x*y*x⁻¹*y⁻¹) = 1
    simp only [map_mul]
    rw [hc x y, mul_assoc (R.ρ y) (R.ρ x), ← map_mul,
        mul_inv_cancel, map_one, mul_one, ← map_mul, mul_inv_cancel, map_one]
  exact hh k.property

/-- If an irreducible constituent factors through the abelianization then it is linear. -/
theorem d_eq_one_of_trivial (R : Irrep G)
    (ht : Representation.IsTrivial (R.ρ.comp (commutator G).subtype)) :
    R.d = 1 := by
  let σ : Representation ℂ (Abelianization G) R.V := R.ρ.ofQuotient (commutator G)
  have : Nontrivial (Subrepresentation σ) :=
    ⟨⊥, ⊤, fun he => (bot_ne_top : (⊥ : Submodule ℂ R.V) ≠ ⊤)
       (congrArg Subrepresentation.toSubmodule he)⟩
  have : σ.IsIrreducible := by
    constructor
    intro P
    let Q : Subrepresentation R.ρ :=
      ⟨P.toSubmodule, fun g => P.apply_mem_toSubmodule (Abelianization.of g)⟩
    rcases eq_bot_or_eq_top Q with h|h
    · have e := congrArg Subrepresentation.toSubmodule h
      exact Or.inl (Subrepresentation.toSubmodule_injective e)
    · have e := congrArg Subrepresentation.toSubmodule h
      exact Or.inr (Subrepresentation.toSubmodule_injective e)
  exact IsIrreducible.finrank_eq_one_of_isMulCommutative σ

/-- A nonlinear irreducible has no nonzero vector fixed by the derived subgroup. -/
theorem invariants_commutator (R : Irrep G) (hd : R.d ≠ 1) :
    Representation.invariants (R.ρ.comp (commutator G).subtype) = ⊥ := by
  let W : Subrepresentation R.ρ :=
    ⟨Representation.invariants (R.ρ.comp (commutator G).subtype),
      fun g _ hv => R.ρ.le_comap_invariants (commutator G) g hv⟩
  rcases eq_bot_or_eq_top W with h|h
  · exact congrArg Subrepresentation.toSubmodule h
  exfalso
  apply hd
  apply R.d_eq_one_of_trivial
  constructor
  intro k
  apply LinearMap.ext
  intro x
  have hx : x ∈ W.toSubmodule := by rw [h]; exact Submodule.mem_top
  exact (Representation.mem_invariants _ _).mp hx k

/-- Exact contribution of one irreducible character on a coset of the derived group. -/
theorem sum_commutator (R : Irrep G) [Fintype (commutator G)] (g : G) :
    (∑ k : commutator G, R.χ (g * (k:G))) =
      if R.d = 1 then (Nat.card (commutator G) : ℂ) * R.χ g else 0 := by
  by_cases hd : R.d = 1
  · rw [ite_eq_left hd]
    simp [χ, Representation.character, map_mul, R.commutator_acts_trivially hd,
      Nat.card_eq_fintype_card]
  rw [ite_eq_right hd]
  let σ : Representation ℂ (commutator G) R.V := R.ρ.comp (commutator G).subtype
  have hzero : ∑ k : commutator G, R.ρ (k:G) = 0 := by
    apply LinearMap.ext
    intro v
    have hv : σ.norm v ∈ σ.invariants :=
      (Representation.mem_invariants _ _).mpr (fun k => σ.self_norm_apply k v)
    have hz : σ.invariants = ⊥ := R.invariants_commutator hd
    rw [hz] at hv
    exact hv
  simp only [χ, Representation.character, map_mul, ← map_sum, ← Finset.mul_sum,
    hzero, mul_zero, map_zero]

end Irrep

end TotalProduct

