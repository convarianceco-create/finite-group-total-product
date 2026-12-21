module

public import Proof.WGProduct
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
The three-dimensional rotation character, realized by signed permutation
matrices. We use integer entries to check the finite sign identities.
-/

noncomputable section
namespace TP144
open QuaternionGroup

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 100000


/-- The axes 0,1,2 denote the classes ±i, ±j, ±k. -/
def axisSign (q : Q) (i : Fin 3) : ℤ :=
  match q with
  | .a x => if x.val % 2 = 0 ∨ i = 0 then 1 else -1
  | .xa x => if (x.val % 2 = 0 ∧ i = 1) ∨ (x.val % 2 = 1 ∧ i = 2) then 1 else -1

def rotEntry (p : Labels) (i j : Fin 3) : ℤ :=
  if (i.val : ZMod 3) = p.2 + (j.val : ZMod 3) then axisSign p.1 i else 0

def rotZ (p : Labels) : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of (rotEntry p)

def T (p : Labels) : Matrix (Fin 3) (Fin 3) ℂ := (Int.castRingHom ℂ).mapMatrix (rotZ p)

theorem T_apply (p : Labels) (i j : Fin 3) :
    T p i j = if (i.val : ZMod 3) = p.2 + (j.val : ZMod 3) then
      (axisSign p.1 i : ℂ) else 0 := by
  simp [T, rotZ, rotEntry]

theorem T_one : T (1,0) = 1 := by
  have h : rotZ (1,0) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [T,h,map_one]

theorem rotZ_mul : ∀ x y : Labels,
    rotZ (x.1 * turn x.2 y.1, x.2 + y.2) = rotZ x * rotZ y := by
  suffices h : ∀ (x y : Labels) (i j : Fin 3),
      rotEntry (x.1 * turn x.2 y.1, x.2 + y.2) i j =
      (rotEntry x i 0 * rotEntry y 0 j + rotEntry x i 1 * rotEntry y 1 j + rotEntry x i 2 * rotEntry y 2 j) by
    intro x y
    ext i j
    simpa [Matrix.mul_apply, Fin.sum_univ_three, rotZ] using h x y i j
  decide +kernel

theorem T_mul (x y : Labels) :
    T (x.1 * turn x.2 y.1, x.2 + y.2) = T x * T y := by
  unfold T
  rw [rotZ_mul, map_mul]

theorem T_trace (q : Q) :
    Matrix.trace (T (q,0)) = 4*((if q = 1 then (1:ℂ) else 0) +
      (if q = QuaternionGroup.a 2 then (1:ℂ) else 0))-1 := by
  have h : ∀ p : Q, Matrix.trace (rotZ (p,0)) = 4*((if p = 1 then (1:ℤ) else 0) +
      (if p = QuaternionGroup.a 2 then (1:ℤ) else 0))-1 := by decide +kernel
  have h' : Matrix.trace (T (q,0)) = (Int.castRingHom ℂ) (Matrix.trace (rotZ (q,0))) := by
    simp [T, Matrix.trace, Matrix.diag, map_sum]
  rw [h', h]
  simp

end TP144
#print axioms TP144.T_mul
#print axioms TP144.T_trace

