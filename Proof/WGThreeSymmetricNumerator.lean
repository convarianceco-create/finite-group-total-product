module

public import Proof.WGThreeSymmetricCount

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Evaluate the symmetric coefficient by enumerating one choice at a time. -/
namespace TP144.Rot.Symmetric
open Finset

private def tupleSum : (n : ℕ) → ((Fin n → Fin 6) → ℤ) → ℤ
  | 0, f => f (fun i => Fin.elim0 i)
  | n+1, f => (List.ofFn (fun i : Fin 6 => tupleSum n (fun a => f (Fin.cons i a)))).sum

private theorem tupleSum_eq (n : ℕ) (f : (Fin n → Fin 6) → ℤ) : tupleSum n f = ∑ a, f a := by
  induction n with
  | zero =>
    simp [tupleSum]
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    rw [tupleSum, List.sum_ofFn]
    simp_rw [ih]
    have h := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Fin 6))
      (fun p => f (Fin.cons p.1 p.2)) f (fun _ => rfl)
    simpa only [Fintype.sum_prod_type] using h

private def summand (a : Fin 6 → Fin 6) : ℤ :=
  traceWeightOnGrid 22 (allCounts a) * ∏ i, coefficient (a i)

def symmetricNumerator : ℤ := tupleSum 6 summand

theorem symmetricNumerator_eq : symmetricNumerator = symmetricTraceSum := by
  rw [symmetricNumerator, tupleSum_eq]
  rfl

private theorem rowSize_allCounts (a : Fin 6 → Fin 6) (i : Fin 3) :
    rowSize (allCounts a) i = ∑ k, degrees (a k) i := by
  unfold rowSize allCounts patternCounts
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h (j : Fin 3) : pattern k j = i ↔ j = (pattern k).symm i :=
    (pattern k).eq_symm_apply.symm
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem colSize_allCounts (a : Fin 6 → Fin 6) (i : Fin 3) :
    colSize (allCounts a) i = ∑ k, degrees (a k) (pattern k i) := by
  unfold colSize allCounts patternCounts
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private def balancedSummand (a : Fin 6 → Fin 6) : ℤ :=
  if ∀ i : Fin 3, (∑ k, degrees (a k) i) = ∑ k, degrees (a k) (pattern k i)
  then summand a else 0

private theorem balancedSummand_eq (a : Fin 6 → Fin 6) : balancedSummand a = summand a := by
  have he (i : Fin 3) := rowSize_allCounts a i
  have hc (i : Fin 3) := colSize_allCounts a i
  simp only [balancedSummand, ← he, ← hc]
  split_ifs with h
  · rfl
  · simp [summand,traceWeightOnGrid_unbalanced 22 (allCounts a) h]

def symmetricChunk (i j : Fin 6) : ℤ :=
  tupleSum 4 (fun a => balancedSummand (Fin.cons i (Fin.cons j a)))

theorem symmetricNumerator_chunks : symmetricNumerator = ∑ i : Fin 6, ∑ j : Fin 6, symmetricChunk i j := by
  have he : balancedSummand = summand := funext balancedSummand_eq
  simp only [symmetricChunk,he,symmetricNumerator]
  change (List.ofFn (fun i : Fin 6 =>
    (List.ofFn (fun j : Fin 6 => tupleSum 4 (fun a => summand (Fin.cons i (Fin.cons j a))))).sum)).sum = _
  simp only [List.sum_ofFn]

end TP144.Rot.Symmetric

#print axioms TP144.Rot.Symmetric.symmetricNumerator_eq
#print axioms TP144.Rot.Symmetric.symmetricNumerator_chunks
