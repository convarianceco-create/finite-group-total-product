module

public import Proof.Sharp
public import Proof.Spin
public import Proof.Compression
public import Proof.WGSign
public import Proof.Rotation

@[expose] public section

/-! Two explicit multivariate coefficients for the extremal candidates. -/
open scoped Classical
noncomputable section
namespace TP144
open TotalProduct QuaternionGroup
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

abbrev Pack := Symbol × Dup
def symbols (e : Ordering Pack) := (List.ofFn fun i => e i).map fun p => rep p.1
def quaternion (e : Ordering Pack) : Q := (foldWord (symbols e)).1

theorem zero_shift (l : List Labels) : (foldWord l).2 = (l.map Prod.snd).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [foldWord, List.map_cons, List.sum_cons, ih]

theorem end_shift (e : Ordering Pack) : foldWord (symbols e) = (quaternion e, 0) := by
  have p (v : Labels) (h : v.2 = 0) : v = (v.1, 0) := Prod.ext rfl h
  refine p (foldWord (symbols e)) ?_
  rw [zero_shift, symbols, List.map_map, List.map_ofFn, List.sum_ofFn]
  have h : ∑ a : Pack, (rep a.1).2 = 0 := by decide +kernel
  exact (Fintype.sum_equiv e _ (fun a => (rep a.1).2) fun _ => rfl).trans h

theorem count_quat (q : Q) :
    ∑ e : Ordering Pack, (if quaternion e = q then (1:ℂ) else 0) = (miniCount q : ℂ) := by
  unfold miniCount
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rfl

theorem mini_prob (c t : Bool) (q : Q) :
    (prob (emb c t q) : ℂ) = (miniCount q : ℂ) / (Nat.factorial 144 : ℂ) := by
  simp only [prob, ways_mini, card, Complex.ofReal_div, Complex.ofReal_natCast]

def exps : Symbol →₀ ℕ := Polar.profile (Prod.fst : Pack → Symbol)
theorem exps_apply (i : Symbol) : exps i = 12 := by rw [exps, Polar.profile_fst, card_dup]

theorem pack_card : Fintype.card Pack = 144 := by
  rw [Fintype.card_prod, card_symbol, card_dup]

variable {d : ℕ}
def traceCoeff (A : Labels → Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  (Matrix.trace (Polar.pencil (A ∘ rep) ^ 144)).coeff exps

theorem word_matrix (A : Labels → Matrix (Fin d) (Fin d) ℂ)
    (ho : A (1,0) = 1) (hm : ∀ x y : Labels, A (x.1 * turn x.2 y.1, x.2 + y.2) = A x * A y)
    (l : List Labels) : (l.map A).prod = A (foldWord l) := by
  induction l with
  | nil => exact ho.symm
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, ih, ← hm]
    rfl

theorem trace_compressed (A : Labels → Matrix (Fin d) (Fin d) ℂ)
    (ho : A (1,0) = 1) (hm : ∀ x y : Labels, A (x.1 * turn x.2 y.1, x.2 + y.2) = A x * A y) :
    (∑ e : Ordering Pack, Matrix.trace (A (quaternion e,0))) =
      (Nat.factorial 12 : ℂ)^12 * traceCoeff A := by
  let B := A ∘ rep
  let f : Pack → Symbol := Prod.fst
  have h := Polar.sum_trace_compressed_matrix (B ∘ f) f (fun _ => (1:ℂ)) B (fun p => by simp)
  have he (e : Ordering Pack) :
      Matrix.trace (A (quaternion e,0)) =
        Matrix.trace (List.ofFn (fun i => (B ∘ f) (e i))).prod := by
    rw [← end_shift, ← word_matrix A ho hm, symbols, List.map_map, List.map_ofFn]
    rfl
  simp_rw [he]
  rw [h]
  have hp (k : Symbol) : Polar.profile f k = 12 := exps_apply k
  simp only [Finset.prod_const_one, one_mul, hp, Finset.prod_const, Finset.card_univ,
    card_symbol, pack_card]
  rfl

theorem trace2_counts :
    (Nat.factorial 12 : ℂ)^12 * traceCoeff S =
      2 * ((miniCount 1 : ℂ) - miniCount (a 2)) := by
  rw [← trace_compressed S S_one S_mul]
  simp_rw [S_trace]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, count_quat, count_quat]

theorem spin_beta :
    traceCoeff S =
      (2 * Polar.balanced2 (Polar.pencil (S ∘ rep)) 144 -
       (Polar.pencil (S ∘ rep)).trace * Polar.balanced2 (Polar.pencil (S ∘ rep)) 143).coeff exps := by
  rw [traceCoeff, Polar.trace_pow_balanced2 _ (by decide : 0 < 144)]

theorem signed_two_coeff (c t : Bool) :
    (signedTwo (centralZ c t) : ℂ) =
      (Nat.factorial 12 : ℂ)^12 * traceCoeff S / (2 * Nat.factorial 144) := by
  rw [trace2_counts, signedTwo, Complex.ofReal_sub]
  have h1 : (prob (1 : W c t) : ℂ) = (miniCount 1 : ℂ) / (Nat.factorial 144 : ℂ) := by
    simpa only [map_one] using mini_prob c t 1
  rw [h1, centralZ, mini_prob]
  rw [← sub_div, mul_div_mul_left _ _ (by norm_num : (2:ℂ) ≠ 0)]

theorem trace3_counts :
    (Nat.factorial 12 : ℂ)^12 * traceCoeff T =
      4 * ((miniCount 1 : ℂ) + miniCount (a 2)) - Nat.factorial 144 := by
  rw [← trace_compressed T T_one T_mul]
  simp_rw [T_trace]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    count_quat, count_quat, Finset.sum_const, Finset.card_univ, orders_card, pack_card,
    nsmul_eq_mul, mul_one]

private theorem third_div (a b f : ℂ) (hf : f ≠ 0) :
    (4 * (a / f + b / f) - 1) / 3 = (4 * (a+b) - f) / (3*f) := by
  field_simp

theorem signed_three_coeff (c t : Bool) :
    (signedThree (centralZ c t) : ℂ) =
      (Nat.factorial 12 : ℂ)^12 * traceCoeff T / (3 * Nat.factorial 144) := by
  have h1 : (prob (1 : W c t) : ℂ) = (miniCount 1 : ℂ) / (Nat.factorial 144 : ℂ) := by
    simpa only [map_one] using mini_prob c t 1
  rw [trace3_counts, signedThree]
  push_cast
  rw [h1, centralZ, mini_prob]
  exact third_div _ _ _ (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')

def normalized {d : ℕ} (A : Labels → Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  (Nat.factorial 12 : ℂ)^12 * traceCoeff A / ((d:ℂ) * Nat.factorial 144)

theorem witness_coeff_exact (c t : Bool) :
    D (W c t) = ‖normalized S‖ / 2 + 3 * ‖normalized T‖ / 8 := by
  rw [witness_D, normalized, normalized, Nat.cast_ofNat, Nat.cast_ofNat,
    ← signed_two_coeff c t, ← signed_three_coeff c t]
  simp [Complex.norm_real, Real.norm_eq_abs]

end TP144
