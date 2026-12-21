module

public import Proof.Evaluation
public import Proof.Transpose

@[expose] public section
/-! Transpose the degree-two calculation to four quaternion coordinates. -/
open scoped Classical
noncomputable section
namespace TP144.Qu
open Polar MvPolynomial Complex
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

abbrev Forms := MvPolynomial (Fin 4) ℂ
abbrev Mat := Matrix (Fin 2) (Fin 2) Forms
def lin (i : Fin 4) (p : Symbol) : ℂ :=
  let v := twiceLift (rep p)
  ![(v.w : ℂ), (v.x : ℂ), (v.y : ℂ), (v.z : ℂ)] i

def B : Mat :=
  (C ((2:ℂ)⁻¹) : Forms) • (!![X (0 : Fin 4) + X (1 : Fin 4) * C I, X (2 : Fin 4) + X (3 : Fin 4) * C I;
    -X (2 : Fin 4) + X (3 : Fin 4) * C I, X (0 : Fin 4) - X (1 : Fin 4) * C I] : Mat)

theorem pencil_eq :
    (substLin lin).toRingHom.mapMatrix B = pencil (S ∘ rep) := by
  apply Matrix.ext
  intro i j
  rw [pencil, Matrix.sum_apply]
  change substLin lin (B i j) = _
  fin_cases i <;> fin_cases j <;>
    simp [B,Matrix.smul_apply, substLin_X,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib] <;>
    refine Finset.sum_congr rfl fun p _ => ?_ <;>
    simp [lin, S, spin, Matrix.smul_apply] <;> ring

def form (p : Symbol) : Forms := ∑ i, C (lin i p) * X i

def formQ (a : Quad) : Forms :=
  C (a.w:ℂ)*X (0 : Fin 4) + C (a.x:ℂ)*X (1 : Fin 4) + C (a.y:ℂ)*X (2 : Fin 4) + C (a.z:ℂ)*X (3 : Fin 4)

theorem formq (p : Symbol) : form p = formQ (twiceLift (rep p)) := by
  simp [form, formQ, lin, Fin.sum_univ_succ]
  ring

def raw : Forms := ∏ p : Symbol, form p

theorem reduction :
    (Nat.factorial 12 : ℂ)^12 * traceCoeff S =
      pair (Matrix.trace (B ^ 144)) (raw ^ 12) := by
  have hfac : fact (R:=ℂ) exps = (Nat.factorial 12 : ℂ)^12 := by
    simp only [fact, exps_apply, Finset.prod_const, Finset.card_univ, card_symbol]
  have h (M : Mat) : Matrix.trace ((substLin lin).toRingHom.mapMatrix M) =
      substLin lin M.trace := by simp [Matrix.trace, Matrix.diag]
  rw [traceCoeff, ← hfac, ← pencil_eq, ← map_pow, h, coeff_substLin]
  simp only [exps_apply, Finset.prod_pow]
  rfl

def normSq : Forms := X (0 : Fin 4) ^ 2 + X (1 : Fin 4) ^ 2 + X (2 : Fin 4) ^ 2 + X (3 : Fin 4) ^ 2

theorem detB : B.det = C ((4:ℂ)⁻¹) * normSq := by
  have hi : (C I : Forms)^2 = -1 := by rw [← map_pow,I_sq,map_neg,map_one]
  have hc : (C ((1:ℂ)/2) : Forms)^2 = C ((1:ℂ)/4) := by
    rw [← map_pow]; congr 1; norm_num
  rw [Matrix.det_fin_two]
  simp only [B, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.of_apply, normSq]
  ring_nf
  simp only [hc,hi]
  ring

theorem traceB : B.trace = X (0 : Fin 4) := by
  have hd : (2:Forms) * C ((2:ℂ)⁻¹) = 1 := by
    rw [← map_ofNat C 2, ← map_mul, mul_inv_cancel₀ (by norm_num : (2:ℂ) ≠ 0), map_one]
  rw [Matrix.trace_fin_two]
  simp [B, Matrix.smul_apply]
  linear_combination (X (0:Fin 4)) * hd

end TP144.Qu
