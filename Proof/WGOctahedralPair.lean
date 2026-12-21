module

public import Proof.WGOctahedralLetters
public import Proof.WGSpinSquareBias

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The trace pairing of the octahedral alphabet in four quaternion coordinates. -/
noncomputable section
namespace TP144.Qu.Octahedral
open MvPolynomial Polar Complex Finset

private def coord (i : Fin 4) (j : Fin 24) : ℂ :=
  ![((lift j).w : ℂ),((lift j).x : ℂ),((lift j).y : ℂ),((lift j).z : ℂ)] i

private def fullPencil : Mat :=
  !![X 0 + X 1 * C I, X 2 + X 3 * C I; -X 2 + X 3 * C I, X 0 - X 1 * C I]

private theorem pencil_of_lifts :
    (substLin coord).toRingHom.mapMatrix fullPencil = pencil (spin ∘ lift) := by
  apply Matrix.ext
  intro i j
  rw [pencil,Matrix.sum_apply]
  change substLin coord (fullPencil i j) = _
  fin_cases i <;> fin_cases j <;>
    simp [fullPencil,substLin_X,sum_mul,← sum_add_distrib,← sum_sub_distrib,← sum_neg_distrib] <;>
    refine sum_congr rfl fun k _ => ?_ <;>
    simp [coord,spin] <;> ring

private theorem full_trace (n : ℕ) : (fullPencil^n).trace = Four.scaledTrace n := by
  have htwo : (2 : Forms) * C ((2:ℂ)⁻¹) = 1 := by
    rw [← map_ofNat C 2, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  have hB : fullPencil = (2 : Forms) • B := by
    unfold B fullPencil
    rw [smul_smul,htwo,one_smul]
  rw [hB,smul_pow,Matrix.trace_smul,smul_eq_mul,trace_lucas]
  rfl

def rawOctahedral : Forms := ∏ j : Fin 24, formQ (lift j)

theorem pair_unnormalized (n q : ℕ) :
    pair (Matrix.trace ((entryVars (Fin 2) ℂ)^n))
      (∏ j : Fin 24, letterForm (spin (lift j))^q) =
        pair (Four.scaledTrace n) (rawOctahedral^q) := by
  classical
  let m : Fin 24 →₀ ℕ := q • full (Fin 24)
  have hm (j : Fin 24) : m j = q := by simp [m,full,Finsupp.single_apply]
  have hpair := trace_pair (spin ∘ lift) m n
  simp only [hm,Function.comp_apply] at hpair
  have htrace (A : Mat) :
      ((substLin coord).toRingHom.mapMatrix A).trace = substLin coord A.trace := by
    simp [Matrix.trace,Matrix.diag]
  have hcoeff := coeff_substLin coord (Matrix.trace (fullPencil^n)) m
  rw [← htrace,map_pow,pencil_of_lifts,full_trace] at hcoeff
  simp only [hm] at hcoeff
  have hform (j : Fin 24) : (∑ i, C (coord i j) * X i : Forms) = formQ (lift j) := by
    simp [coord,formQ,Fin.sum_univ_four]
  simp only [hform,prod_pow] at hcoeff
  exact hpair.symm.trans hcoeff

theorem lengthSq_prod : (∏ j : Fin 24, lengthSq (lift j)) = 2^28 := by decide +kernel

private theorem letter_smul (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    letterForm (c • A) = C c * letterForm A := by
  simp only [letterForm,mul_sum,Matrix.smul_apply,smul_eq_mul,map_mul,mul_assoc]

theorem pair_normalized_even (n r : ℕ) :
    pair (Matrix.trace ((entryVars (Fin 2) ℂ)^n))
      (∏ j : Fin 24, letterForm (letter j)^(2*r)) =
        ((2:ℂ)^(28*r))⁻¹ * pair (Four.scaledTrace n) (rawOctahedral^(2*r)) := by
  classical
  have hterm (j : Fin 24) : letterForm (letter j)^(2*r) =
      C (((lengthSq (lift j) : ℂ)⁻¹)^r) * letterForm (spin (lift j))^(2*r) := by
    have hs : (denominator j : ℂ)^2 = (lengthSq (lift j) : ℂ) := by
      have hn : 0 ≤ (lengthSq (lift j) : ℝ) := by exact_mod_cast (lengthSq_lift_pos j).le
      simpa [denominator] using congrArg Complex.ofReal (Real.sq_sqrt hn)
    rw [letter,letter_smul,mul_pow,← map_pow,pow_mul ((denominator j : ℂ)⁻¹),inv_pow,hs]
  simp_rw [hterm]
  rw [prod_mul_distrib,← map_prod,prod_pow,prod_inv_distrib,← Int.cast_prod,lengthSq_prod,Int.cast_pow,
    Int.cast_ofNat,← inv_pow,← pow_mul,Polar.pair_comm (Matrix.trace _),pair_cmul,
    Polar.pair_comm _ (Matrix.trace _),pair_unnormalized]
  rw [← inv_pow]

end TP144.Qu.Octahedral

#print axioms TP144.Qu.Octahedral.pair_normalized_even

