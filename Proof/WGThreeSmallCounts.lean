module

public import Proof.WGRotationPairCounts

@[expose] public section

/-! Evaluate the degree-three trace pairing on products of finite monomial sums. -/
namespace TP144.Rot
open Polar Polar.Three MvPolynomial Finset

abbrev EntryGrid := Fin 3 → Fin 3 → ℕ

def rowSize (A : EntryGrid) (i : Fin 3) : ℕ := ∑ j, A i j

def colSize (A : EntryGrid) (j : Fin 3) : ℕ := ∑ i, A i j

def rowFactorOnGrid (n : ℕ) (A : EntryGrid) : ℤ :=
  if (∀ i, rowSize A i = colSize A i) ∧ rowSize A 0 + (rowSize A 1 + rowSize A 2) = n then
    (rowSize A 0).factorial * (rowSize A 1).factorial * (rowSize A 2).factorial
  else 0

def dropEntry (k : Cell) (A : EntryGrid) : EntryGrid :=
  fun i j => A i j - if (i,j) = k then 1 else 0

def takeGridEntry (k : Cell) (F : EntryGrid → ℤ) (A : EntryGrid) : ℤ :=
  (A k.1 k.2 : ℤ) * F (dropEntry k A)

def traceWeightOnGrid (n : ℕ) (A : EntryGrid) : ℤ :=
  let single (i : Fin 3) := takeGridEntry (i,i) (rowFactorOnGrid (n+1)) A
  let double (i j : Fin 3) :=
    takeGridEntry (i,i) (takeGridEntry (j,j) (rowFactorOnGrid n)) A -
      takeGridEntry (i,j) (takeGridEntry (j,i) (rowFactorOnGrid n)) A
  3 * rowFactorOnGrid (n+2) A - 2 * (single 0 + single 1 + single 2) +
    (double 0 1 + double 0 2 + double 1 2)

noncomputable section

def gridCounts (A : EntryGrid) : Counts :=
  Finsupp.equivFunOnFinite.symm (fun k => A k.1 k.2)

@[simp] theorem gridCounts_apply (A : EntryGrid) (k : Cell) : gridCounts A k = A k.1 k.2 := by
  simp [gridCounts]

private theorem rows_gridCounts (A : EntryGrid) (i : Fin 3) : rows (gridCounts A) i = rowSize A i := by
  simp [rows, rowSize, Finsupp.finsetSum_apply, Finsupp.single_apply, Fintype.sum_prod_type]

private theorem cols_gridCounts (A : EntryGrid) (j : Fin 3) : cols (gridCounts A) j = colSize A j := by
  simp [cols, colSize, Finsupp.finsetSum_apply, Finsupp.single_apply, Fintype.sum_prod_type]

private theorem rowFactor_gridCounts (n : ℕ) (A : EntryGrid) :
    rowFactor n (gridCounts A) = rowFactorOnGrid n A := by
  simp [rowFactor, rowFactorOnGrid, Finsupp.ext_iff, total, rows_gridCounts,
    cols_gridCounts, fact, Fin.prod_univ_three]

private theorem dropEntry_gridCounts (k : Cell) (A : EntryGrid) :
    gridCounts A - Finsupp.single k 1 = gridCounts (dropEntry k A) := by
  ext r
  simp [dropEntry, Finsupp.tsub_apply, Finsupp.single_apply, eq_comm]

theorem traceWeight_gridCounts (n : ℕ) (A : EntryGrid) :
    traceWeight n (gridCounts A) = traceWeightOnGrid n A := by
  simp only [traceWeight, fixedEntry, fixedMinor, takeEntry, dropEntry_gridCounts,
    gridCounts_apply, rowFactor_gridCounts, traceWeightOnGrid, takeGridEntry]

theorem traceWeightOnGrid_unbalanced (n : ℕ) (A : EntryGrid)
    (h : ¬ ∀ i, rowSize A i = colSize A i) :
    traceWeightOnGrid n A = 0 := by
  rw [← traceWeight_gridCounts]
  apply traceWeight_unbalanced
  intro he
  apply h
  intro i
  rw [← rows_gridCounts, ← cols_gridCounts, he]

theorem pair_trace_prod_monomials {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (n : ℕ) (m : I → J → Counts) (c : I → J → ℤ) :
    pair (Matrix.trace (matrix^(n+2)))
      (∏ i, ∑ j, monomial (m i j) (c i j : ℂ)) =
      ((∑ a : I → J, traceWeight n (∑ i, m i (a i)) * ∏ i, c i (a i) : ℤ) : ℂ) := by
  classical
  rw [Fintype.prod_sum, Polar.pair_comm]
  simp only [Polar.pair_sum, Int.cast_sum, Int.cast_mul, Int.cast_prod]
  apply sum_congr rfl
  intro a _
  rw [Polar.pair_comm, ← MvPolynomial.monomial_sum_prod, pair_monomial]
  have hh := weighted_trace n (∑ i, m i (a i))
  rw [weighted] at hh
  rw [hh]

end

end TP144.Rot

#print axioms TP144.Rot.traceWeight_gridCounts
#print axioms TP144.Rot.pair_trace_prod_monomials
