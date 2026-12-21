module

public import Proof.QuaternionPair

@[expose] public section
noncomputable section
namespace TP144.Qu
open Polar MvPolynomial
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

def prod4 (a b c d : Forms) := a*b*c*d

def octic (a b c d : Forms) :=
  ((a^2 + b^2 - c^2 - d^2)^2 - 4*a^2*b^2 - 4*c^2*d^2)^2 - 64*(a*b*c*d)^2

def block (a b c d : Forms) := -16 * prod4 a b c d * octic a b c d

private theorem three (f : ZMod 3 → Forms) :
    ∏ x, f x = f 0 * f 1 * f 2 := by
  rw [← (ZMod.finEquiv 3).prod_comp f, Fin.prod_univ_three]
  rfl

theorem raw_eq : raw = block (X 0) (X 1) (X 2) (X 3) := by
  simp only [raw, Fintype.prod_prod_type, Fintype.prod_bool, three, formq]
  change ((formQ ⟨0,0,0,2⟩ * formQ ⟨1,1,-1,-1⟩ * formQ ⟨-1,-1,1,-1⟩) * (formQ ⟨0,0,2,0⟩ * formQ ⟨1,-1,-1,1⟩ * formQ ⟨-1,1,-1,-1⟩)) * ((formQ ⟨0,2,0,0⟩ * formQ ⟨1,-1,1,-1⟩ * formQ ⟨-1,-1,-1,1⟩) * (formQ ⟨2,0,0,0⟩ * formQ ⟨-1,-1,-1,-1⟩ * formQ ⟨-1,1,1,1⟩)) = _
  norm_num [formQ,block,prod4,octic]
  simp only [map_ofNat]
  ring

/-- Twice-scaled trace powers in four commuting indeterminates. -/
def lucas (a n : Forms) : ℕ → Forms
  | 0 => 2
  | 1 => a
  | k+2 => a * lucas a n (k+1) - n * lucas a n k

theorem trace_lucas (k : ℕ) :
    (B^k).trace = lucas (X 0) (C ((4:ℂ)⁻¹) * normSq) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [lucas]
  | one => rw [pow_one,traceB,lucas]
  | more k h₁ h₂ =>
    rw [lucas, ← h₁, ← h₂, ← traceB, ← detB, pow_add, Polar.matrix_sq, mul_sub,
      Matrix.trace_sub, mul_smul_comm, mul_smul_comm, mul_one, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul, pow_succ]

def target2 : Forms := lucas (X 0) (C ((4:ℂ)⁻¹) * normSq) 144

theorem eval2_iff :
    Eval2 ↔ pair target2 (block (X 0) (X 1) (X 2) (X 3) ^ 12) =
      (val2 : ℂ) * (2 * Nat.factorial 144) := by
  rw [Eval2, reduction, raw_eq, trace_lucas]
  rfl

end TP144.Qu
