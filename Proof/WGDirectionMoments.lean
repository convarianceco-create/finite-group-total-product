module

public import Proof.WGThreeAverage

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Positive direction moments in `d+1` complex dimensions.
This uses independent beta variables to split the unit mass successively. -/

noncomputable section
open Finset MeasureTheory
open scoped ComplexConjugate Interval

namespace TotalProduct.DirectionMoments

def mass : (d : ℕ) → (Fin d → ℝ) → Fin (d+1) → ℝ
  | 0, _ => fun _ => 1
  | d+1, q => Fin.cons (q 0) (fun i => (1-q 0) * mass d (Fin.tail q) i)

theorem mass_nonneg (d : ℕ) (q : Fin d → ℝ) (hq : ∀ i, q i ∈ Set.Icc 0 1) (i : Fin (d+1)) :
    0 ≤ mass d q i := by
  induction d with
  | zero => exact zero_le_one
  | succ d ih =>
    refine Fin.cases (hq 0).1 (fun j => ?_) i
    rw [mass, Fin.cons_succ]
    exact mul_nonneg (sub_nonneg.mpr (hq 0).2) (ih (Fin.tail q) (fun j => hq j.succ) j)

theorem mass_sum (d : ℕ) (q : Fin d → ℝ) : ∑ i, mass d q i = 1 := by
  induction d with
  | zero => simp [mass]
  | succ d ih => rw [mass, Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ, ← mul_sum, ih, mul_one]; ring

private theorem continuous_mass (d : ℕ) (i : Fin (d+1)) : Continuous fun q => mass d q i := by
  induction d with
  | zero => exact continuous_const
  | succ d ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [mass, Fin.cons_zero] using (continuous_apply (0 : Fin (d+1)) : Continuous fun q : Fin (d+1) → ℝ => q 0)
    · simp only [mass, Fin.cons_succ]
      exact (continuous_const.sub (continuous_apply 0)).mul
        ((ih j).comp (continuous_pi fun i => continuous_apply i.succ))

private def density (d : ℕ) (t : ℝ) : ℝ := ((d : ℝ) + 1) * (1-t)^d

private theorem density_one (d : ℕ) : (∫ t in (0 : ℝ)..1, density d t) = 1 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hd : ((d : ℂ)+1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero d)
  simp only [density, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_sub, intervalIntegral.integral_const_mul]
  have h := ThreeAverage.beta_nat 0 d
  simp only [pow_zero, one_mul, Nat.factorial_zero, zero_add, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ, Nat.cast_zero] at h
  rw [h]
  field_simp [hd, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)]

def radial : (d : ℕ) → ((Fin d → ℝ) → ℂ) → ℂ
  | 0, f => f Fin.elim0
  | d+1, f => ∫ t in (0 : ℝ)..1, (density d t : ℂ) * radial d (fun q => f (Fin.cons t q))

private theorem radial_zero (d : ℕ) : radial d (fun _ => 0) = 0 := by induction d <;> simp [radial, *]

private theorem radial_congr (d : ℕ) {f g : (Fin d → ℝ) → ℂ}
    (h : ∀ q, (∀ i, q i ∈ Set.Icc 0 1) → f q = g q) : radial d f = radial d g := by
  induction d with
  | zero => exact h _ (fun i => Fin.elim0 i)
  | succ d ih =>
    rw [radial, radial]
    apply intervalIntegral.integral_congr
    intro t ht
    apply congrArg (fun x : ℂ => (density d t : ℂ) * x)
    exact ih (fun q hq => h _ (Fin.cases (by simpa using ht) (fun i => by simpa using hq i)))

theorem norm_radial_le (d : ℕ) (f : (Fin d → ℝ) → ℂ) {B : ℝ}
    (h : ∀ q, (∀ i, q i ∈ Set.Icc 0 1) → ‖f q‖ ≤ B) : ‖radial d f‖ ≤ B := by
  induction d with
  | zero => exact h _ (fun i => Fin.elim0 i)
  | succ d ih =>
    have hd : Continuous (fun t : ℝ => density d t * B) := by unfold density; fun_prop
    rw [radial]
    refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ (hd.intervalIntegrable 0 1)).trans ?_
    · refine Filter.Eventually.of_forall fun t ht => ?_
      have hw : 0 ≤ density d t := mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr ht.2) _)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left
        (ih _ (fun q hq => h _ (Fin.cases (show t ∈ Set.Icc 0 1 from ⟨ht.1.le, ht.2⟩)
          (fun i => by simpa using hq i)))) hw
    · rw [intervalIntegral.integral_mul_const, density_one, one_mul]

private theorem radial_const_mul (d : ℕ) (c : ℂ) (f : (Fin d → ℝ) → ℂ) :
    radial d (fun u => c * f u) = c * radial d f := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [radial, ih]
    simp_rw [mul_left_comm (↑(density d _) : ℂ) c, intervalIntegral.integral_const_mul]

private theorem continuous_radial_param (d : ℕ) {T : Type*} [TopologicalSpace T]
    {f : T × (Fin d → ℝ) → ℂ} (hf : Continuous f) :
    Continuous fun x => radial d (fun q => f (x,q)) := by
  induction d generalizing T with
  | zero => exact hf.comp (continuous_id.prodMk continuous_const)
  | succ d ih =>
    have hcons : Continuous (fun p : (T × ℝ) × (Fin d → ℝ) =>
        (p.1.1, Fin.cons (α := fun _ : Fin (d+1) => ℝ) p.1.2 p.2)) := by
      apply continuous_fst.fst.prodMk
      apply continuous_pi
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]
        exact continuous_snd.comp continuous_fst
      · simp only [Fin.cons_succ]
        exact (continuous_apply j).comp continuous_snd
    have hh := ih (hf.comp hcons)
    have hw : Continuous fun t : ℝ => (density d t : ℂ) := by unfold density; fun_prop
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t => (density d t : ℂ) * radial d (fun q => f (x, Fin.cons t q)))
      ((hw.comp continuous_snd).mul hh) 0 1

private theorem radial_add (d : ℕ) {f g : (Fin d → ℝ) → ℂ} (hf : Continuous f) (hg : Continuous g) :
    radial d (fun u => f u + g u) = radial d f + radial d g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hcons : Continuous (fun p : ℝ × (Fin d → ℝ) =>
        Fin.cons (α := fun _ : Fin (d+1) => ℝ) p.1 p.2) := by
      apply continuous_pi
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using (continuous_fst : Continuous fun p : ℝ × (Fin d → ℝ) => p.1)
      · simp only [Fin.cons_succ]
        exact (continuous_apply j).comp continuous_snd
    have hc (t : ℝ) : Continuous (fun q : Fin d → ℝ => Fin.cons (α := fun _ : Fin (d+1) => ℝ) t q) :=
      hcons.comp (show Continuous (fun q : Fin d → ℝ => (t,q)) from continuous_const.prodMk continuous_id)
    have hw : Continuous fun t : ℝ => (density d t : ℂ) := by unfold density; fun_prop
    simp only [radial]
    calc
      _ = ∫ t in (0 : ℝ)..1, (density d t : ℂ) *
          (radial d (fun q => f (Fin.cons t q)) + radial d (fun q => g (Fin.cons t q))) := by
        apply intervalIntegral.integral_congr
        intro t _
        exact congrArg (fun z : ℂ => (density d t : ℂ)*z) (ih (hf.comp (hc t)) (hg.comp (hc t)))
      _ = _ := by
        simp only [mul_add]
        exact intervalIntegral.integral_add ((hw.mul (continuous_radial_param d (hf.comp hcons))).intervalIntegrable 0 1)
          ((hw.mul (continuous_radial_param d (hg.comp hcons))).intervalIntegrable 0 1)

/-- The radial probability on the simplex has the Dirichlet factorial moments. -/
theorem radial_monomial (d : ℕ) (a : Fin (d+1) → ℕ) :
    radial d (fun q => ∏ i, ((mass d q i : ℝ) : ℂ)^a i) =
      (d.factorial : ℂ) * (∏ i, ((a i).factorial : ℂ)) / ((∑ i, a i) + d).factorial := by
  induction d with
  | zero => simp [radial, mass, Nat.factorial_ne_zero]
  | succ d ih =>
    let A := ∑ i : Fin (d+1), a i.succ
    let K : ℂ := (d.factorial : ℂ) * (∏ i : Fin (d+1), ((a i.succ).factorial : ℂ)) / (A+d).factorial
    have h (t : ℝ) (q : Fin d → ℝ) :
        (∏ i, ((mass (d+1) (Fin.cons t q) i : ℝ) : ℂ)^a i) =
          ((t : ℂ)^a 0 * (1-(t : ℂ))^A) * ∏ i : Fin (d+1), ((mass d q i : ℝ) : ℂ)^a i.succ := by
      simp only [mass, Fin.cons_zero, Fin.tail_cons, Fin.prod_univ_succ (n := d+1), Fin.cons_succ,
        Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, mul_pow, prod_mul_distrib, A,
        prod_pow_eq_pow_sum]
      ring
    simp only [radial]
    simp_rw [h, radial_const_mul, ih (fun i => a i.succ)]
    change (∫ t in (0 : ℝ)..1, (density d t : ℂ) * (((t : ℂ)^a 0 * (1-(t : ℂ))^A) * K)) = _
    have he (t : ℝ) : (density d t : ℂ) * (((t : ℂ)^a 0 * (1-(t : ℂ))^A) * K) =
        ((d : ℂ)+1) * K * ((t : ℂ)^a 0 * (1-(t : ℂ))^(A+d)) := by
      simp only [density, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast,
        Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_sub, pow_add]
      ring
    simp_rw [he, intervalIntegral.integral_const_mul, ThreeAverage.beta_nat]
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    change ((d : ℂ)+1) * K * ((a 0).factorial * ((A+d).factorial : ℂ) / (a 0 + (A+d) + 1).factorial) =
      ((d+1).factorial : ℂ) * (((a 0).factorial : ℂ) * ∏ i : Fin (d+1), ((a i.succ).factorial : ℂ)) /
        (a 0 + A + (d+1)).factorial
    rw [show a 0 + (A+d) + 1 = a 0 + A + (d+1) by omega, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    dsimp only [K]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (A+d)),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a 0+A+(d+1)))]

def sample {d N : ℕ} (ζ : ℂ) (p : Fin (d+1) → Fin N) (q : Fin d → ℝ) (i : Fin (d+1)) : ℂ :=
  (Real.sqrt (mass d q i) : ℂ) * ζ ^ (p i).val

theorem sample_unit {d N : ℕ} (hN : N ≠ 0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (p : Fin (d+1) → Fin N) (q : Fin d → ℝ) (hq : ∀ i, q i ∈ Set.Icc 0 1) :
    (∑ i, ‖sample ζ p q i‖^2) = 1 := by
  have h := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hN
  simp only [sample, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, h, one_pow, mul_one,
    sq_abs, Real.sq_sqrt (mass_nonneg d q hq _)]
  exact mass_sum d q

def avg (d N : ℕ) (ζ : ℂ) (f : (Fin (d+1) → ℂ) → ℂ) : ℂ :=
  radial d fun q => (∑ p : Fin (d+1) → Fin N, f (sample ζ p q)) / (N : ℂ)^(d+1)

theorem avg_const_mul (d N : ℕ) (ζ c : ℂ) (f : (Fin (d+1) → ℂ) → ℂ) :
    avg d N ζ (fun u => c * f u) = c * avg d N ζ f := by
  simp only [avg, ← mul_sum, mul_div_assoc, radial_const_mul]

theorem avg_add (d N : ℕ) (ζ : ℂ) {f g : (Fin (d+1) → ℂ) → ℂ} (hf : Continuous f) (hg : Continuous g) :
    avg d N ζ (fun u => f u + g u) = avg d N ζ f + avg d N ζ g := by
  have hsample (p : Fin (d+1) → Fin N) : Continuous fun q => sample ζ p q := by
    apply continuous_pi fun i => ?_
    exact ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_mass d i))).mul continuous_const)
  simp only [avg, sum_add_distrib, add_div]
  exact radial_add d ((continuous_finsetSum _ fun p _ => hf.comp (hsample p)).div_const _)
    ((continuous_finsetSum _ fun p _ => hg.comp (hsample p)).div_const _)

theorem avg_sum {ι : Type*} (d N : ℕ) (ζ : ℂ) (S : Finset ι) (f : ι → (Fin (d+1) → ℂ) → ℂ)
    (hf : ∀ i ∈ S, Continuous (f i)) : avg d N ζ (fun u => ∑ i ∈ S, f i u) = ∑ i ∈ S, avg d N ζ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [avg, radial_zero]
  | @insert i S hi ih =>
    simp_rw [sum_insert hi]
    have hS : ∀ j ∈ S, Continuous (f j) := fun j hj => hf j (mem_insert_of_mem hj)
    rw [avg_add d N ζ (hf i (mem_insert_self _ _)) (continuous_finsetSum S hS), ih hS]

theorem norm_avg_le {d N : ℕ} (hN : N ≠ 0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (f : (Fin (d+1) → ℂ) → ℂ) {B : ℝ}
    (hf : ∀ u, (∑ i, ‖u i‖^2) = 1 → ‖f u‖ ≤ B) : ‖avg d N ζ f‖ ≤ B := by
  apply norm_radial_le
  intro q hq
  rw [norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ p : Fin (d+1) → Fin N, ‖f (sample ζ p q)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin (d+1) → Fin N, B := sum_le_sum fun p _ => hf _ (sample_unit hN hζ p q hq)
    _ = _ := by simp [mul_comm]

/-- Exact mixed moments for complex unit directions in arbitrary dimension.
The phase order only needs to exceed each coordinate exponent. -/
theorem avg_monomial {d N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (a b : Fin (d+1) → ℕ) (ha : ∀ i, a i < N) (hb : ∀ i, b i < N) :
    avg d N ζ (fun u => ∏ i, conj (u i)^a i * (u i)^b i) =
      if a = b then (d.factorial : ℂ) * (∏ i, ((a i).factorial : ℂ)) / ((∑ i, a i) + d).factorial else 0 := by
  have hn : (N : ℂ)^(d+1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := ha 0; omega))
  have phase (q : Fin d → ℝ) :
      (∑ p : Fin (d+1) → Fin N, ∏ i, conj (sample ζ p q i)^a i * (sample ζ p q i)^b i) =
        (∏ i, (Real.sqrt (mass d q i) : ℂ) ^ (a i + b i)) *
          ∏ i, if a i = b i then (N : ℂ) else 0 := by
    simp only [sample, map_mul, Complex.conj_ofReal, mul_pow]
    calc
      _ = ∑ p : Fin (d+1) → Fin N, (∏ i, (Real.sqrt (mass d q i) : ℂ) ^ (a i + b i)) *
          ∏ i, conj (ζ ^ (p i).val)^a i * (ζ ^ (p i).val)^b i := by
        refine sum_congr rfl fun p _ => ?_
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun i _ => ?_
        rw [pow_add]; ring
      _ = _ := by
        rw [← mul_sum, ← Fintype.prod_sum (fun i (p : Fin N) => conj (ζ ^ p.val)^a i * (ζ ^ p.val)^b i)]
        simp_rw [ThreeAverage.phase_sum hζ (ha _) (hb _)]
  unfold avg
  simp_rw [phase]
  by_cases hab : a = b
  · subst b
    rw [ite_eq_left rfl, ← radial_monomial d a]
    apply radial_congr
    intro q hq
    simp only [ite_true, prod_const, card_univ, Fintype.card_fin, mul_div_cancel_right₀ _ hn, ← two_mul]
    refine prod_congr rfl fun i _ => ?_
    rw [pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt (mass_nonneg d q hq i)]
  · obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra! h
      exact hab (funext h)
    rw [ite_eq_right hab]
    have hprod : (∏ i, if a i = b i then (N : ℂ) else 0) = 0 :=
      prod_eq_zero (mem_univ i) (ite_eq_right hi)
    simp [hprod, radial_zero]

end TotalProduct.DirectionMoments

#print axioms TotalProduct.DirectionMoments.norm_radial_le
#print axioms TotalProduct.DirectionMoments.radial_monomial
#print axioms TotalProduct.DirectionMoments.norm_avg_le
#print axioms TotalProduct.DirectionMoments.avg_monomial
