module

public import Proof.WGKleinTrace
public import Proof.WGUniformPair
public import Proof.Spin
public import Proof.Upper
public import Proof.WGKleinFactorialBound

@[expose] public section

/-! Exact bias when the degree-two representation has a uniform quaternion alphabet. -/

noncomputable section
open MvPolynomial Finset Polar

namespace TotalProduct.Klein

def representative (i : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  TP144.spin (![⟨1,0,0,0⟩, ⟨0,1,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,1⟩] i)

theorem pencil_eq : TotalProduct.Klein.pencil = Polar.pencil representative := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pencil, pure, Polar.pencil, representative, TP144.spin, Fin.sum_univ_succ,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, rename_X,
      smul_eq_mul, -Finset.sum_const]

theorem card_of_uniform {G : Type*} [Fintype G] [DecidableEq G] (q : ℕ) (f : G → Fin 4)
    (hcard : ∀ s : Fin 4, Fintype.card {g // f g = s} = q) :
    Fintype.card G = 4*q := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
  simp [hcard]

private theorem binomial_ratio (t : ℕ) :
    ((8*t).choose (2*t) : ℝ) = ((8*t).factorial : ℝ) /
      (((2*t).factorial : ℝ)*((6*t).factorial : ℝ)) := by
  have h := Nat.choose_mul_factorial_mul_factorial (by omega : 2*t ≤ 8*t)
  rw [show 8*t-2*t = 6*t by omega] at h
  apply (eq_div_iff (by positivity : (((2*t).factorial : ℝ)*((6*t).factorial : ℝ)) ≠ 0)).2
  rw [← mul_assoc]
  exact_mod_cast h

private theorem multinomial_ratio (t : ℕ) :
    ((uniformExponent 3 t).multinomial : ℝ) = ((3*t).factorial : ℝ)/(t.factorial : ℝ)^3 := by
  have h := Nat.multinomial_spec (univ : Finset (Fin 3)) (uniformExponent 3 t)
  rw [← Finsupp.multinomial_eq_of_support_subset (subset_univ (uniformExponent 3 t).support)] at h
  simp only [uniformExponent_apply, prod_const, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  apply (eq_div_iff (by positivity : (t.factorial : ℝ)^3 ≠ 0)).2
  rw [mul_comm]
  exact_mod_cast h

theorem norm_bias_of_uniform {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (Y : Irrep G) (hd : Y.d = 2) (b : Module.Basis (Fin 2) ℂ Y.V) (t : ℕ)
    (f : G → Fin 4) (z : G → ℂ) (hz : ∀ g, ‖z g‖ = 1)
    (hr : ∀ g, LinearMap.toMatrix b b (Y.ρ g) = z g • representative (f g))
    (hcard : ∀ s : Fin 4, Fintype.card {g // f g = s} = 2*t) :
    ‖Y.bias‖ = ((3*t).factorial : ℝ) * ((2*t).factorial : ℝ)^3 /
      ((t.factorial : ℝ)^3 * ((6*t).factorial : ℝ)) := by
  have hn : Fintype.card G = 8*t := (card_of_uniform (2*t) f hcard).trans (by omega)
  rw [Y.norm_bias_eq_pair_of_uniform b f representative z hz hr (2*t) hcard, hn, hd]
  have hp := trace_pair representative (uniformExponent 4 (2*t)) (8*t)
  simp only [uniformExponent_apply, ← pencil_eq, trace_coeff] at hp
  rw [← hp]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, Complex.norm_natCast,
    Complex.norm_two, fact, uniformExponent_apply, prod_const, card_univ, Fintype.card_fin]
  rw [binomial_ratio, multinomial_ratio]
  field_simp
  ring

theorem load_lt_two_of_uniform {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (Y : Irrep G) (hd : Y.d = 2) (b : Module.Basis (Fin 2) ℂ Y.V) (t : ℕ)
    (f : G → Fin 4) (z : G → ℂ) (hz : ∀ g, ‖z g‖ = 1)
    (hr : ∀ g, LinearMap.toMatrix b b (Y.ρ g) = z g • representative (f g))
    (hcard : ∀ s : Fin 4, Fintype.card {g // f g = s} = 2*t) :
    load Y < 2 := by
  have hn : Fintype.card G = 8*t := (card_of_uniform (2*t) f hcard).trans (by omega)
  have hs : scale (8*t) = (27 : ℝ)^t := by
    unfold scale
    rw [show (3*(8*t : ℕ) : ℝ)/8 = ((3*t : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul]
    norm_num
  rw [load, norm_bias_of_uniform Y hd b t f z hz hr hcard, hn, hs]
  convert scaledFactorial_lt_two t using 1
  unfold scaledFactorial
  ring

theorem load_eq_zero_of_odd_alphabet {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (Y : Irrep G) (b : Module.Basis (Fin 2) ℂ Y.V) (q : ℕ) (ho : Odd q)
    (f : G → Fin 4) (z : G → ℂ) (hz : ∀ g, ‖z g‖ = 1)
    (hr : ∀ g, LinearMap.toMatrix b b (Y.ρ g) = z g • representative (f g))
    (hcard : ∀ s : Fin 4, Fintype.card {g // f g = s} = q) :
    load Y = 0 := by
  have hn := card_of_uniform q f hcard
  have hp := trace_pair representative (uniformExponent 4 q) (4*q)
  simp only [uniformExponent_apply, ← pencil_eq, trace_coeff_odd q ho, mul_zero] at hp
  rw [load, Y.norm_bias_eq_pair_of_uniform b f representative z hz hr q hcard, hn, ← hp,
    norm_zero, zero_div, mul_zero]

theorem load_lt_two_of_quaternion_alphabet {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (Y : Irrep G) (hd : Y.d = 2) (b : Module.Basis (Fin 2) ℂ Y.V) (q : ℕ)
    (f : G → Fin 4) (z : G → ℂ) (hz : ∀ g, ‖z g‖ = 1)
    (hr : ∀ g, LinearMap.toMatrix b b (Y.ρ g) = z g • representative (f g))
    (hcard : ∀ s : Fin 4, Fintype.card {g // f g = s} = q) :
    load Y < 2 := by
  rcases Nat.even_or_odd q with he | ho
  · obtain ⟨t, ht⟩ := he
    rw [ht] at hcard
    exact load_lt_two_of_uniform Y hd b t f z hz hr (by simpa only [two_mul] using hcard)
  · rw [load_eq_zero_of_odd_alphabet Y b q ho f z hz hr hcard]
    norm_num

end TotalProduct.Klein

#print axioms TotalProduct.Klein.norm_bias_of_uniform
#print axioms TotalProduct.Klein.load_lt_two_of_uniform
#print axioms TotalProduct.Klein.load_lt_two_of_quaternion_alphabet
