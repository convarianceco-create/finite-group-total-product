module

public import Proof.WGSpinQuaternionAlphabet
public import Proof.SparseProof
public import Proof.Tables
public import Proof.WGRotationPairCounts

@[expose] public section

/-! The four-coordinate integer formula for the degree-two bias in the quaternion case. -/
noncomputable section
open Polar MvPolynomial Finset TotalProduct

namespace Four
open TP144.Qu

theorem answer_eq_uniform (q : ℕ) : (answer q : ℂ) =
    (2:ℂ)^(12*q) * pair (Matrix.trace (B^(12*q))) (raw^q) := by
  rw [answer, combine_val,(val_iter _).1,val_pow,val_letters,scaledTrace]
  have h : (2:F)^(12*q) = C ((2:ℂ)^(12*q)) := by rw [map_pow,map_ofNat]
  rw [h, pair_cmul, ← raw_eq, trace_lucas]

end Four

namespace TP144.Qu

private theorem pair_spin_entries (n q : ℕ) :
    pair (Matrix.trace ((entryVars (Fin 2) ℂ)^n))
      (∏ s : Symbol, letterForm (S (rep s))^q) =
      pair (Matrix.trace (B^n)) (raw^q) := by
  let m : Symbol →₀ ℕ := q • full Symbol
  have hm (s : Symbol) : m s = q := by
    simp [m, full, Finsupp.single_apply]
  have h₁ := trace_pair (S ∘ rep) m n
  simp only [hm, Function.comp_apply] at h₁
  have h₂ := coeff_substLin lin (Matrix.trace (B^n)) m
  have hmap (A : Mat) : Matrix.trace ((substLin lin).toRingHom.mapMatrix A) =
      substLin lin (Matrix.trace A) := by simp [Matrix.trace, Matrix.diag]
  rw [← hmap, map_pow, pencil_eq] at h₂
  simp only [hm] at h₂
  change fact m * (pencil (S ∘ rep) ^ n).trace.coeff m =
    pair (Matrix.trace (B^n)) (∏ s : Symbol, form s ^ q) at h₂
  rw [Finset.prod_pow] at h₂
  exact h₁.symm.trans h₂

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem norm_bias_eq_spin_answer_of_alphabet (X : Irrep G) (hd : X.d = 2)
    (b : Module.Basis (Fin 2) ℂ X.V) (q : ℕ) (f : G → Symbol) (z : G → ℂ)
    (hz : ∀ g, ‖z g‖ = 1) (hr : ∀ g, LinearMap.toMatrix b b (X.ρ g) = z g • S (rep (f g)))
    (hcard : ∀ s : Symbol, Fintype.card {g // f g = s} = q) :
    Fintype.card G = 12*q ∧
      ‖X.bias‖ = ((Four.answer q).natAbs : ℝ) / ((2 : ℝ)^(12*q) * (2*(12*q).factorial)) := by
  have hn := Rot.card_eq_uniform_rotation f q hcard
  have h := X.norm_bias_eq_pair_of_uniform b f (S ∘ rep) z hz hr q hcard
  simp only [Function.comp_apply] at h
  rw [hd, Nat.cast_ofNat, hn, pair_spin_entries] at h
  have he : ((Four.answer q).natAbs : ℝ) =
      (2 : ℝ)^(12*q) * ‖pair (Matrix.trace (B^(12*q))) (raw^q)‖ := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← Complex.norm_intCast, Four.answer_eq_uniform,
      norm_mul, norm_pow, Complex.norm_ofNat]
  refine ⟨hn, ?_⟩
  rw [h,he, mul_div_mul_left _ _ (by positivity : (2:ℝ)^(12*q) ≠ 0)]

theorem norm_bias_eq_spin_answer (X : Irrep G) (hx : TensorTest.Tetra X)
    (hc : Nat.card (commutator G) = 8) :
    ∃ q : ℕ, Fintype.card G = 12*q ∧
      ‖X.bias‖ = ((Four.answer q).natAbs : ℝ) / ((2 : ℝ)^(12*q) * (2*(12*q).factorial)) := by
  obtain ⟨b,q,f,z,hz,hr,hcard⟩ := spin_alphabet_of_quaternion X hx hc
  exact ⟨q, norm_bias_eq_spin_answer_of_alphabet X hx.1 b q f z hz hr hcard⟩

def spinRowCheck (r : ℕ) : Prop :=
  0 < (row (24*r)).2 ∧
    3^(9*r) * (Four.answer (2*r)).natAbs * (row (24*r)).2 ≤
      (2*(row (24*r)).1) * (2^(24*r) * (2*(24*r).factorial))

theorem spinRowCheck_of_value (r : ℕ) {v : ℤ} (h : Four.answer (2*r) = v)
    (hc : 0 < (row (24*r)).2 ∧ 3^(9*r) * v.natAbs * (row (24*r)).2 ≤
      (2*(row (24*r)).1) * (2^(24*r) * (2*(24*r).factorial))) : spinRowCheck r :=
  (congrArg (fun z : ℤ => 0 < (row (24*r)).2 ∧ 3^(9*r) * z.natAbs * (row (24*r)).2 ≤
      (2*(row (24*r)).1) * (2^(24*r) * (2*(24*r).factorial))) h).mpr hc

theorem spin_load_of_answer_check (X : Irrep G) (r : ℕ) (hn : Fintype.card G = 24*r)
    (hbias : ‖X.bias‖ = ((Four.answer (2*r)).natAbs : ℝ) /
      ((2:ℝ)^(24*r) * (2*(24*r).factorial))) (ht : spinRowCheck r) :
    load X ≤ 2 * halfCap (Fintype.card G) := by
  have hscale : scale (24*r) = (3:ℝ)^(9*r) := by
    rw [scale, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have hd : (0:ℝ) < (row (24*r)).2 := by exact_mod_cast ht.1
  have hh : (0:ℝ) < (2:ℝ)^(24*r) * (2*(24*r).factorial) := by positivity
  rw [load, hn, hscale, hbias, halfCap]
  simp only [← mul_div_assoc]
  exact (div_le_div_iff₀ hh hd).mpr (by exact_mod_cast ht.2)

theorem spin_load_of_row_check (X : Irrep G) (hx : TensorTest.Tetra X) (hc : Nat.card (commutator G) = 8)
    (r : ℕ) (hn : Fintype.card G = 24*r) (ht : spinRowCheck r) :
    load X ≤ 2 * halfCap (Fintype.card G) := by
  obtain ⟨q,hq,hbias⟩ := norm_bias_eq_spin_answer X hx hc
  have hq' : q = 2*r := by omega
  subst q
  rw [show 12*(2*r) = 24*r by omega] at hbias
  exact spin_load_of_answer_check X r hn hbias ht

end TP144.Qu

#print axioms Four.answer_eq_uniform
#print axioms TP144.Qu.norm_bias_eq_spin_answer
#print axioms TP144.Qu.spin_load_of_row_check
