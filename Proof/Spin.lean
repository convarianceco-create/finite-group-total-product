module

public import Proof.WGProduct
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Two explicit characters on Q₈ ⋊ C₃. Integer quaternions keep the checks
of the structure constants in the kernel. No table of product probabilities. -/
open scoped Classical
noncomputable section
namespace TP144
open QuaternionGroup Complex
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def timesL (x y : Labels) : Labels := (x.1 * turn x.2 y.1, x.2 + y.2)
structure Quad where
  w : ℤ
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

def qm (a b : Quad) : Quad :=
  ⟨a.w*b.w-a.x*b.x-a.y*b.y-a.z*b.z, a.w*b.x+a.x*b.w+a.y*b.z-a.z*b.y,
   a.w*b.y-a.x*b.z+a.y*b.w+a.z*b.x, a.w*b.z+a.x*b.y-a.y*b.x+a.z*b.w⟩
def dbl (a : Quad) : Quad := ⟨2*a.w, 2*a.x, 2*a.y, 2*a.z⟩
def qcoord : Q → Quad
  | .a i => match i.val with
    | 0 => ⟨1,0,0,0⟩
    | 1 => ⟨0,1,0,0⟩
    | 2 => ⟨-1,0,0,0⟩
    | _ => ⟨0,-1,0,0⟩
  | .xa i => match i.val with
    | 0 => ⟨0,0,1,0⟩
    | 1 => ⟨0,0,0,-1⟩
    | 2 => ⟨0,0,-1,0⟩
    | _ => ⟨0,0,0,1⟩

def twiceLift (p : Labels) : Quad :=
  qm (qcoord p.1) (match p.2.val with
    | 0 => ⟨2,0,0,0⟩
    | 1 => ⟨-1,-1,-1,-1⟩
    | _ => ⟨-1,1,1,1⟩)

theorem table2 : ∀ x y : Labels, qm (twiceLift x) (twiceLift y) =
    dbl (twiceLift (timesL x y)) := by decide +kernel

def spin (a : Quad) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a.w : ℂ) + a.x * I, (a.y : ℂ) + a.z * I;
      -(a.y : ℂ) + a.z * I, (a.w : ℂ) - a.x * I]

theorem spin_mul (a b : Quad) : spin (qm a b) = spin a * spin b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spin, qm, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [I_sq] <;> ring

theorem spin_dbl (a : Quad) : spin (dbl a) = (2:ℂ) • spin a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spin, dbl] <;> ring

def S (p : Labels) := (2:ℂ)⁻¹ • spin (twiceLift p)
theorem S_mul (x y : Labels) : S (timesL x y) = S x * S y := by
  unfold S
  rw [smul_mul_assoc, mul_smul_comm, ← spin_mul, table2, spin_dbl, inv_smul_smul₀]
  norm_num

theorem S_one : S (1,0) = 1 := by
  change (2:ℂ)⁻¹ • spin ⟨2,0,0,0⟩ = _
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [spin, Matrix.one_apply]

theorem S_trace (q : Q) : Matrix.trace (S (q,0)) =
    2 * ((if q = 1 then (1:ℂ) else 0) - (if q = a 2 then (1:ℂ) else 0)) := by
  have h : ∀ r : Q, (twiceLift (r,0)).w =
      2*((if r = 1 then (1:ℤ) else 0) - (if r = a 2 then (1:ℤ) else 0)) := by decide +kernel
  simp only [S,Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply,Matrix.smul_apply,smul_eq_mul,spin]
  simp [h]
  ring

end TP144
