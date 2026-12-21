module

public import Proof.WGCombinedMinors
public import Proof.WGGeneralBias

@[expose] public section

/-! The directional integrand factors through the combined homogeneous polynomial. -/

noncomputable section
open Finset MvPolynomial

namespace TotalProduct.Fock

theorem minorMonomial_homogeneous {I : Type*} [DecidableEq I] (T : MinorTerm I) :
    (minorMonomial T).IsHomogeneous T.rows.card := by
  apply isHomogeneous_monomial
  rw [Finsupp.degree_apply, idx_support, ← T.card_edges]
  calc
    _ = ∑ i ∈ T.edges, (1 : ℕ) := sum_congr rfl fun i hi => by rw [idx_apply, ite_eq_left hi]
    _ = _ := by simp

theorem principalMinorSum_homogeneous (r j : ℕ) :
    (DirectionMoments.principalMinorSum (Matrix.mvPolynomialX (Fin (r+1)) (Fin (r+1)) ℂ) j).IsHomogeneous j := by
  rw [principalMinorSum_entries]
  refine IsHomogeneous.sum _ _ _ fun s hs => IsHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [← minorMonomial_eq (MinorTerm.mk s σ), ← (mem_powersetCard.mp hs).2]
  exact minorMonomial_homogeneous ⟨s,σ⟩

theorem combinedMinors_homogeneous (r : ℕ) (a : Fin (r+1)) (w : ℕ → ℂ) :
    (combinedMinors r a w).IsHomogeneous r := by
  unfold combinedMinors
  refine IsHomogeneous.sum _ _ _ fun j hj => ?_
  have h := (((isHomogeneous_X ℂ (a,a)).pow (r-j)).C_mul (w j)).mul (principalMinorSum_homogeneous r j)
  rw [one_mul, Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hj))] at h
  exact h

end TotalProduct.Fock

namespace TotalProduct.DirectionMoments

variable {r : ℕ} {R S : Type*} [CommRing R] [CommRing S]

theorem map_principalMinorSum (f : R →+* S) (B : Matrix (Fin (r+1)) (Fin (r+1)) R) (j : ℕ) :
    f (principalMinorSum B j) = principalMinorSum (B.map f) j := by
  rw [principalMinorSum, map_sum, principalMinorSum]
  refine sum_congr rfl fun s _ => ?_
  rw [RingHom.map_det]
  rfl

/-- The signed minor weights before dividing by dimension and the common binomial factor. -/
def combinedWeight (r m j : ℕ) : ℂ := ((r+1 : ℂ) - j) * (-1)^j * ((m-j+r).choose r)

theorem combinedWeight_boundary (r m : ℕ) : combinedWeight r m (r+1) = 0 := by
  simp [combinedWeight, Nat.cast_succ]

variable [Algebra ℂ R]

theorem eval_combinedMinors (B : Matrix (Fin (r+1)) (Fin (r+1)) R) (a : Fin (r+1)) (w : ℕ → ℂ) :
    aeval (fun ij => B ij.1 ij.2) (Fock.combinedMinors r a w) =
      ∑ j ∈ range (r+1), algebraMap ℂ R (w j) * B a a ^ (r-j) * principalMinorSum B j := by
  let f : MvPolynomial (Fin (r+1) × Fin (r+1)) ℂ →ₐ[ℂ] R := aeval (fun ij => B ij.1 ij.2)
  have hB : (Matrix.mvPolynomialX (Fin (r+1)) (Fin (r+1)) ℂ).map f = B :=
    Matrix.mvPolynomialX_mapMatrix_aeval ℂ B
  unfold Fock.combinedMinors
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  simp only [map_mul, map_pow, aeval_X, aeval_C]
  change _ * _ * f (principalMinorSum (Matrix.mvPolynomialX (Fin (r+1)) (Fin (r+1)) ℂ) j) = _
  rw [show f (principalMinorSum (Matrix.mvPolynomialX (Fin (r+1)) (Fin (r+1)) ℂ) j) = principalMinorSum B j by
    exact (map_principalMinorSum f.toRingHom _ _).trans (congrArg (fun A => principalMinorSum A j) hB)]

theorem traceIntegrand_factored (B : Matrix (Fin (r+1)) (Fin (r+1)) R) (m : ℕ) (hm : r ≤ m)
    (u : Fin (r+1) → ℂ) :
    traceIntegrand B m u =
      (∑ j ∈ range (r+1), algebraMap ℂ R (combinedWeight r m j) * quadratic B u ^ (r-j) *
        principalMinorSum B j) * quadratic B u ^ (m-r) := by
  let x := quadratic B u
  let f (j k : ℕ) : R := ((k+r).choose r : ℂ) •
    (((r+1 : R) - j) * ((-1)^j * principalMinorSum B j) * x^k)
  change (∑ ij ∈ antidiagonal m, f ij.1 ij.2) = _
  rw [Nat.sum_antidiagonal_eq_sum_range_succ f,
    ← sum_subset (range_mono (Nat.succ_le_succ hm)) (s₁ := range (r+1)), sum_mul]
  · refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ r := Nat.le_of_lt_succ (mem_range.mp hj)
    have he : m-j = (r-j)+(m-r) := by omega
    have hp : x^(m-j) = x^(r-j)*x^(m-r) := by rw [← pow_add, ← he]
    change f j (m-j) = algebraMap ℂ R (combinedWeight r m j) * x^(r-j) * principalMinorSum B j * x^(m-r)
    simp only [f, hp, combinedWeight, Algebra.smul_def, map_mul, map_add, map_sub, map_one, map_natCast,
      map_pow, map_neg]
    ring
  · intro j _ hj
    have h := le_of_not_gt (mt mem_range.mpr hj)
    rcases eq_or_lt_of_le h with e | l
    · subst j
      simp [f, Nat.cast_succ]
    · have hz : principalMinorSum B j = 0 := by
        unfold principalMinorSum
        apply sum_eq_zero
        intro s hs
        have hs' := card_le_univ s
        rw [(mem_powersetCard.mp hs).2, Fintype.card_fin] at hs'
        omega
      simp [f, hz]

end TotalProduct.DirectionMoments

#print axioms TotalProduct.Fock.combinedMinors_homogeneous
#print axioms TotalProduct.DirectionMoments.traceIntegrand_factored
