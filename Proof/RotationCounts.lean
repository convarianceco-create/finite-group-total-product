module

public import Proof.EntryCoeff
public import Proof.ThreeCoeff

@[expose] public section

/-!
# Explicit weights for the signed rotation trace

The three contributions use zero, one or two prescribed entries.
Writing a zero multiplicity in a prescribed position contributes zero.
No factorial of a negative argument is required.
-/
noncomputable section
namespace TP144.Rot
open Polar Polar.Three MvPolynomial
open TotalProduct (signedThree)
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

def rowFactor (n : ℕ) (m : Counts) : ℤ :=
  if rows m = cols m ∧ total m = n then fact (R:=ℤ) (rows m) else 0

def takeEntry (k : Cell) (F : Counts → ℤ) (m : Counts) : ℤ :=
  (m k : ℤ) * F (m - Finsupp.single k 1)

def oneFixed (i : Fin 3) (m : Counts) : ℤ :=
  takeEntry (i,i) (rowFactor 143) m

def twoFixed (i j : Fin 3) (m : Counts) : ℤ :=
  takeEntry (i,i) (takeEntry (j,j) (rowFactor 142)) m -
    takeEntry (i,j) (takeEntry (j,i) (rowFactor 142)) m

def signedWeight (m : Counts) : ℤ :=
  3 * rowFactor 144 m - 2 * (oneFixed 0 m + oneFixed 1 m + oneFixed 2 m) +
  (twoFixed 0 1 m + twoFixed 0 2 m + twoFixed 1 2 m)

theorem rowFactor_eq (n : ℕ) (m : Counts) :
    weighted (H matrix n) m = (rowFactor n m : ℂ) := by
  rw [matrix, weighted_H, rowFactor]
  simp [fact, Int.cast_prod]

theorem minor_eq (i j : Fin 3) (m : Counts) :
    weighted (minor matrix i j * H matrix 142) m = (twoFixed i j m : ℂ) := by
  rw [minor, sub_mul, mul_assoc, mul_assoc, weighted_sub]
  have h (i j : Fin 3) : matrix i j = X (i,j) := rfl
  simp only [h, weighted_X, rowFactor_eq, twoFixed, takeEntry, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast]

theorem trace_eq (m : Counts) :
    weighted (matrix.trace * H matrix 143) m =
      ((oneFixed 0 m + oneFixed 1 m + oneFixed 2 m : ℤ) : ℂ) := by
  have h (i : Fin 3) : matrix i i = X (i,i) := rfl
  simp only [Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply, add_mul,
    weighted_add, h, weighted_X, rowFactor_eq, oneFixed, takeEntry, Int.cast_add, Int.cast_mul,
    Int.cast_natCast]

theorem weight_eq (m : Counts) :
    weighted weight m = (signedWeight m : ℂ) := by
  rw [weight, mul_assoc 2, weighted_add, weighted_sub]
  have h2 (F : Forms) : weighted (2 * F) m = 2 * weighted F m := by
    rw [two_mul, weighted_add, two_mul]
  have h3 (F : Forms) : weighted (3 * F) m = 3 * weighted F m := by
    rw [show 3 * F = 2*F + F by ring, weighted_add, h2]
    ring
  rw [h3,h2,rowFactor_eq,trace_eq,sec,add_mul,add_mul,weighted_add,weighted_add,
    minor_eq,minor_eq,minor_eq]
  simp [signedWeight]

theorem pair_blocks :
    pair weight blocks = ∑ m ∈ blocks.support, (signedWeight m : ℂ) * blocks.coeff m := by
  exact Finset.sum_congr rfl fun m _ =>
    congrArg (fun a : ℂ => a * blocks.coeff m) (weight_eq m)

theorem signed_three_counts (c t : Bool) :
    (signedThree (centralZ c t) : ℂ) =
    (∑ m ∈ blocks.support, (signedWeight m : ℂ) * blocks.coeff m) / (3 * Nat.factorial 144) := by
  rw [signed_three, pair_blocks]

theorem eval3_counts_iff :
    Eval3 ↔ (∑ m ∈ blocks.support, (signedWeight m : ℂ) * blocks.coeff m)
      = (val3 : ℂ) * (3 * Nat.factorial 144) := by
  rw [eval3_iff, pair_blocks]

end TP144.Rot
#print axioms TP144.Rot.signed_three_counts
#print axioms TP144.Rot.eval3_counts_iff
