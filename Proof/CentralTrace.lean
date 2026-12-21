module

public import Proof.Transport
public import Proof.Polar
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

/-!
The Fourier transform of the ordering measure is scalar on any irreducible.
All sums below are over labelled orderings and are unnormalized.
-/

noncomputable section
namespace TotalProduct

variable {G V : Type*} [Group G] [Fintype G] [DecidableEq G]
  [AddCommGroup V] [Module ℂ V]

/-- Matrix pencil in any chosen basis, with commuting letter variables. -/
def groupPencil {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Representation ℂ G V) (b : Module.Basis ι ℂ V) :=
  Polar.pencil (fun g => LinearMap.toMatrix b b (ρ g))

theorem coeff_trace_character {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Representation ℂ G V) (b : Module.Basis ι ℂ V) :
    (Matrix.trace (groupPencil ρ b ^ Fintype.card G)).coeff (Polar.full G)
      = ∑ e : Ordering G, ρ.character (outcome e) := by
  let rep : G →* Matrix ι ι ℂ :=
    { toFun := fun g => LinearMap.toMatrixAlgEquiv b (ρ g)
      map_one' := by simp
      map_mul' := by intro g h; rw [map_mul, map_mul] }
  change (Matrix.trace (Polar.pencil rep ^ Fintype.card G)).coeff (Polar.full G) = _
  rw [Polar.coeff_trace_rep]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact (LinearMap.trace_eq_matrix_trace ℂ b (ρ (outcome e))).symm

/-- The unnormalized operator commutes with every group element. -/
theorem commute_outcome (ρ : Representation ℂ G V) (g : G) :
    (∑ e : Ordering G, ρ (outcome e)) * ρ g =
      ρ g * (∑ e : Ordering G, ρ (outcome e)) := by
  calc
    _ = ∑ e : Ordering G, ρ (g * outcome e * g⁻¹) * ρ g := by
      rw [← Finset.sum_mul, conj_sum g ρ]
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← map_mul, inv_mul_cancel_right, map_mul]

variable [FiniteDimensional ℂ V]

omit [DecidableEq G] in
theorem norm_char_le (ρ : Representation ℂ G V) (g : G) :
    ‖ρ.character g‖ ≤ (Module.finrank ℂ V : ℝ) := by
  have hs := IsAlgClosed.splits (ρ g).charpoly
  rw [Representation.character, Module.End.trace_eq_sum_roots_charpoly_of_splits hs]
  refine (norm_multiset_sum_le _).trans ?_
  have hnorm (z : ℂ) (hz : z ∈ (ρ g).charpoly.roots) : ‖z‖ = 1 := by
    have hpow := ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ z).mpr
      ((Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mp hz)).pow (Fintype.card G)
    rw [← map_pow, pow_card_eq_one, map_one] at hpow
    obtain ⟨v, hv⟩ := hpow.exists_hasEigenvector
    have hroot : z ^ Fintype.card G = 1 := by
      apply smul_left_injective ℂ (show v ≠ 0 from hv.2)
      exact hv.apply_eq_smul.symm.trans (one_smul ℂ v).symm
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg z) (Fintype.card_pos (α := G)).ne').mp
    rw [← norm_pow, hroot, norm_one]
  rw [Multiset.map_congr rfl hnorm, Multiset.map_const', Multiset.sum_replicate,
    ← hs.natDegree_eq_card_roots, LinearMap.charpoly_natDegree, nsmul_eq_mul, mul_one]

variable [Nontrivial V]

theorem sum_rep_outcome (ρ : Representation ℂ G V) [ρ.IsIrreducible] :
    (∑ e : Ordering G, ρ (outcome e)) =
    ((∑ e : Ordering G, ρ.character (outcome e)) /
      (Module.finrank ℂ V : ℂ)) • (1 : Module.End ℂ V) := by
  let T : ρ.IntertwiningMap ρ :=
    { toLinearMap := ∑ e : Ordering G, ρ (outcome e)
      isIntertwining' := fun g => commute_outcome ρ g }
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).2 T
  have hs : c • (1 : Module.End ℂ V) = ∑ e : Ordering G, ρ (outcome e) :=
    congrArg Representation.IntertwiningMap.toLinearMap hc
  have htrace := congrArg (LinearMap.trace ℂ V) hs
  rw [map_smul, LinearMap.trace_one, smul_eq_mul, map_sum] at htrace
  have hd : (Module.finrank ℂ V : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) (M := V)).ne'
  rw [← hs]
  exact congrArg (fun z : ℂ => z • (1 : Module.End ℂ V)) ((eq_div_iff hd).mpr htrace)

theorem sum_character_outcome_mul (ρ : Representation ℂ G V) [ρ.IsIrreducible] (g : G) :
    (∑ e : Ordering G, ρ.character (outcome e * g)) =
      ((∑ e : Ordering G, ρ.character (outcome e)) /
        (Module.finrank ℂ V : ℂ)) * ρ.character g := by
  unfold Representation.character
  simp only [map_mul]
  rw [← map_sum, ← Finset.sum_mul, sum_rep_outcome, smul_mul_assoc, one_mul, map_smul,
    smul_eq_mul]
  rfl

end TotalProduct

#print axioms TotalProduct.norm_char_le
#print axioms TotalProduct.coeff_trace_character
#print axioms TotalProduct.sum_rep_outcome
#print axioms TotalProduct.sum_character_outcome_mul

