module

public import Proof.WGThreeSymmetricAlphabet

@[expose] public section

/-! An integer coefficient formula for the six quartic blocks of the symmetric model. -/
namespace TP144.Rot.Symmetric
open Polar Polar.Three MvPolynomial Finset

def degrees (j : Fin 6) : Fin 3 → ℕ :=
  ![![4,0,0], ![0,4,0], ![0,0,4], ![2,2,0], ![2,0,2], ![0,2,2]] j

def coefficient (j : Fin 6) : ℤ := ![1, 1, 1, -2, -2, -2] j

def patternCounts (p : Equiv.Perm (Fin 3)) (t : Fin 6) : EntryGrid :=
  fun i j => if p j = i then degrees t i else 0

def allCounts (a : Fin 6 → Fin 6) : EntryGrid :=
  fun i j => ∑ k, patternCounts (pattern k) (a k) i j

def symmetricTraceSum : ℤ :=
  ∑ a : Fin 6 → Fin 6, traceWeightOnGrid 22 (allCounts a) * ∏ i, coefficient (a i)

noncomputable section

private theorem counts_split (p : Equiv.Perm (Fin 3)) (t : Fin 6) :
    gridCounts (patternCounts p t) =
      ∑ i : Fin 3, Finsupp.single (i,p.symm i) (degrees t i) := by
  ext k
  rcases k with ⟨i,j⟩
  simp [patternCounts, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq,
    p.eq_symm_apply.symm, eq_comm, ite_and]

private theorem monomial_split (p : Equiv.Perm (Fin 3)) (t : Fin 6) :
    monomial (gridCounts (patternCounts p t)) (coefficient t : ℂ) =
      C (coefficient t : ℂ) * ∏ i : Fin 3, (entryVar p i) ^ degrees t i := by
  simp only [counts_split, entryVar, X_pow_eq_monomial, ← monomial_sum_one, C_mul_monomial, mul_one]

theorem blocks_monomial (p : Equiv.Perm (Fin 3)) :
    quartic (entryVar p 0) (entryVar p 1) (entryVar p 2) =
      ∑ t, monomial (gridCounts (patternCounts p t)) (coefficient t : ℂ) := by
  simp only [monomial_split, Fin.prod_univ_three, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [quartic, degrees, coefficient, map_ofNat]
  ring

theorem pair_symmetric :
    pair (Matrix.trace (matrix ^ 24)) (∏ p : Equiv.Perm (Fin 4), letterForm (model p)) =
      (symmetricTraceSum : ℂ) := by
  have hcounts (a : Fin 6 → Fin 6) :
      (∑ i, gridCounts (patternCounts (pattern i) (a i))) = gridCounts (allCounts a) := by
    ext k
    simp [allCounts, Finsupp.finsetSum_apply]
  rw [product_forms]
  simp_rw [blocks_monomial]
  have h := pair_trace_prod_monomials 22
    (fun i t => gridCounts (patternCounts (pattern i) t)) (fun _ t => coefficient t)
  simp only [hcounts, traceWeight_gridCounts] at h
  exact h

end
end TP144.Rot.Symmetric

#print axioms TP144.Rot.Symmetric.pair_symmetric
