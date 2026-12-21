module

public import Proof.Evaluation
public import Proof.ThreeRecurrence
public import Proof.Transpose

@[expose] public section

/-!
# The rotation certificate at order 144

Only nine entry variables remain after transposition. The right argument
of the factorial pairing consists of three quartic blocks to the twelfth
power. No numerical value of the resulting pairing is assumed.
-/
noncomputable section
namespace TP144
namespace Rot
open Polar MvPolynomial TotalProduct

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

abbrev Entries := Fin 3 × Fin 3
abbrev Forms := MvPolynomial Entries ℂ

/-- Nonzero column in the row i of the cyclic permutation pattern s. -/
def col (i : Fin 3) (s : ZMod 3) : Fin 3 :=
  (ZMod.finEquiv 3).symm ((i.val : ZMod 3) - s)

theorem col_iff : ∀ (i j : Fin 3) (s : ZMod 3),
    ((i.val : ZMod 3) = s + (j.val : ZMod 3)) ↔ j = col i s := by decide +kernel

def x (s : ZMod 3) (i : Fin 3) : Forms := X (i,col i s)

theorem form (v : Bool × Bool) (s : ZMod 3) :
    letterForm (T (rep (v,s))) =
    ∑ i : Fin 3, C (axisSign (symbolQ v) i : ℂ) * x s i := by
  rw [letterForm,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [rep, T_apply, col_iff, x, apply_ite C, ite_mul]

/-- The degree-four sign factor shared by all three cyclic shifts. -/
def quartic (x y z : Forms) : Forms :=
  x^4 + y^4 + z^4 - 2*(x^2*y^2 + x^2*z^2 + y^2*z^2)

theorem signs (s : ZMod 3) :
    ∏ v : Bool × Bool, letterForm (T (rep (v,s))) =
      quartic (x s 0) (x s 1) (x s 2) := by
  simp only [form, Fintype.prod_prod_type, Fintype.prod_bool, Fin.sum_univ_three, quartic]
  change (C ((-1:ℤ):ℂ) * x s 0 + C ((-1:ℤ):ℂ) * x s 1 + C ((1:ℤ):ℂ) * x s 2) *
      (C ((-1:ℤ):ℂ) * x s 0 + C ((1:ℤ):ℂ) * x s 1 + C ((-1:ℤ):ℂ) * x s 2) *
     ((C ((1:ℤ):ℂ) * x s 0 + C ((-1:ℤ):ℂ) * x s 1 + C ((-1:ℤ):ℂ) * x s 2) *
      (C ((1:ℤ):ℂ) * x s 0 + C ((1:ℤ):ℂ) * x s 1 + C ((1:ℤ):ℂ) * x s 2)) = _
  simp only [Int.cast_neg, Int.cast_one, map_neg, map_one]
  ring

def blocks : Forms :=
  ∏ s : ZMod 3, (quartic (x s 0) (x s 1) (x s 2))^12

theorem block_product :
    (∏ j : Symbol, letterForm ((T ∘ rep) j) ^ exps j) = blocks := by
  simp only [exps_apply, Function.comp_apply]
  rw [Fintype.prod_prod_type, Finset.prod_comm]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [Finset.prod_pow, signs]

def matrix : Matrix (Fin 3) (Fin 3) Forms := entryVars (Fin 3) ℂ

def weight : Forms :=
  3 * Three.H matrix 144 - 2 * matrix.trace * Three.H matrix 143
    + Three.sec matrix * Three.H matrix 142

/-- The transpose and homogeneous recurrences, specialized to 144. -/
theorem reduction :
    (Nat.factorial 12 : ℂ)^12 * traceCoeff T = pair weight blocks := by
  have hfac : fact (R:=ℂ) exps = (Nat.factorial 12 : ℂ)^12 := by
    simp only [fact, exps_apply, Finset.prod_const, Finset.card_univ, card_symbol]
  have ht : Matrix.trace ((entryVars (Fin 3) ℂ)^144) = weight :=
    Three.trace_pow matrix 142
  rw [traceCoeff, ← hfac, trace_pair, block_product, ht]

theorem signed_three (c t : Bool) :
    (signedThree (centralZ c t) : ℂ) = pair weight blocks / (3 * Nat.factorial 144) := by
  rw [signed_three_coeff, reduction]

theorem eval3_iff :
    Eval3 ↔ pair weight blocks = (val3 : ℂ) * (3 * Nat.factorial 144) := by
  rw [Eval3, reduction]

end Rot
end TP144
#print axioms TP144.Rot.signed_three
#print axioms TP144.Rot.eval3_iff
