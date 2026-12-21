module

public import Proof.Fourier
public import Proof.ThreeCoeff

@[expose] public section

/-! Finite coefficient reduction for projective representatives with equal fibers. -/

noncomputable section
open Finset MvPolynomial Polar

namespace TotalProduct.Irrep

variable {G I S : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]

theorem bias_eq_pair (Y : Irrep G) (b : Module.Basis I ℂ Y.V) :
    Y.bias = pair (Matrix.trace ((entryVars I ℂ)^Fintype.card G))
      (∏ g : G, letterForm (LinearMap.toMatrix b b (Y.ρ g))) /
      ((Y.d : ℂ) * (Fintype.card G).factorial) := by
  have h := trace_pair (fun g : G => LinearMap.toMatrix b b (Y.ρ g)) (full G) (Fintype.card G)
  have hfull (g : G) : full G g = 1 := by
    simp [full, Finsupp.finsetSum_apply, Finsupp.single_apply]
  simp only [fact, hfull, Nat.factorial_one, Nat.cast_one, prod_const_one, one_mul, pow_one] at h
  rw [bias_coeff Y b, groupPencil, h]

omit [DecidableEq I] in
private theorem letterForm_smul (z : ℂ) (A : Matrix I I ℂ) :
    letterForm (z • A) = C z * letterForm A := by
  simp only [letterForm, mul_sum, Matrix.smul_apply, smul_eq_mul, map_mul, mul_assoc]

theorem norm_bias_eq_pair_of_uniform (Y : Irrep G) (b : Module.Basis I ℂ Y.V)
    (f : G → S) (A : S → Matrix I I ℂ) (z : G → ℂ)
    (hz : ∀ g, ‖z g‖ = 1) (hr : ∀ g, LinearMap.toMatrix b b (Y.ρ g) = z g • A (f g))
    (q : ℕ) (hcard : ∀ s : S, Fintype.card {g // f g = s} = q) :
    ‖Y.bias‖ = ‖pair (Matrix.trace ((entryVars I ℂ)^Fintype.card G))
      (∏ s : S, letterForm (A s)^q)‖ / ((Y.d : ℝ) * (Fintype.card G).factorial) := by
  have hprod : (∏ g : G, letterForm (A (f g))) = ∏ s : S, letterForm (A s)^q := by
    have h := (Fintype.prod_fiberwise' f (fun s => letterForm (A s))).symm
    simpa only [prod_const, card_univ, hcard] using h
  rw [Y.bias_eq_pair b]
  simp_rw [hr, letterForm_smul]
  rw [prod_mul_distrib, ← map_prod, hprod, Polar.pair_comm _ (C _ * _), pair_cmul, Polar.pair_comm,
    norm_div, norm_mul, norm_mul, norm_prod, prod_eq_one (fun g _ => hz g), one_mul,
    Complex.norm_natCast, Complex.norm_natCast]

end TotalProduct.Irrep

namespace TP144.Rot
open TotalProduct

def uniformBlocks (q : ℕ) : Forms := ∏ s : ZMod 3, (quartic (x s 0) (x s 1) (x s 2))^q

theorem uniform_block_product (q : ℕ) :
    (∏ s : Symbol, letterForm (T (rep s))^q) = uniformBlocks q := by
  rw [Fintype.prod_prod_type, Finset.prod_comm]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [Finset.prod_pow, signs]

theorem norm_bias_eq_uniform_blocks {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (Y : Irrep G) (hd : Y.d = 3) (b : Module.Basis (Fin 3) ℂ Y.V)
    (f : G → Symbol) (z : G → ℂ) (hz : ∀ g, ‖z g‖ = 1)
    (hr : ∀ g, LinearMap.toMatrix b b (Y.ρ g) = z g • T (rep (f g)))
    (q : ℕ) (hcard : ∀ s : Symbol, Fintype.card {g // f g = s} = q) :
    ‖Y.bias‖ = ‖pair (Matrix.trace (matrix ^ Fintype.card G)) (uniformBlocks q)‖ /
      (3 * (Fintype.card G).factorial) := by
  have h := Y.norm_bias_eq_pair_of_uniform b f (fun s => T (rep s)) z hz hr q hcard
  rw [uniform_block_product, hd, Nat.cast_ofNat] at h
  exact h

end TP144.Rot

#print axioms TotalProduct.Irrep.bias_eq_pair
#print axioms TotalProduct.Irrep.norm_bias_eq_pair_of_uniform
#print axioms TP144.Rot.norm_bias_eq_uniform_blocks
