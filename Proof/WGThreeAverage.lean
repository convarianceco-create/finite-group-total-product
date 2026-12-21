module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! A positive average of unit directions in three complex coordinates.
Finite phase averaging is exact for coordinate exponents below the phase order. -/

noncomputable section
open Finset MeasureTheory
open scoped ComplexConjugate Interval

namespace TotalProduct.ThreeAverage

theorem beta_nat (a b : ℕ) :
    (∫ t in (0 : ℝ)..1, (t : ℂ)^a * (1 - (t : ℂ))^b) =
      (a.factorial : ℂ) * b.factorial / (a + b + 1).factorial := by
  have ha : 0 < ((a : ℂ) + 1).re := by simp; positivity
  have hb : 0 < ((b : ℂ) + 1).re := by simp; positivity
  have he : (a : ℂ) + 1 + ((b : ℂ) + 1) = ((a + b + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
  have h := Complex.betaIntegral_eq_Gamma_mul_div ((a : ℂ) + 1) ((b : ℂ) + 1) ha hb
  rw [he, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial] at h
  simpa [Complex.betaIntegral, Complex.cpow_natCast] using h

def mass (t s : ℝ) : Fin 3 → ℝ := ![t, (1 - t) * s, (1 - t) * (1 - s)]

theorem mass_nonneg {t s : ℝ} (ht : t ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) (i : Fin 3) :
    0 ≤ mass t s i := by
  fin_cases i
  · exact ht.1
  · exact mul_nonneg (sub_nonneg.mpr ht.2) hs.1
  · exact mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hs.2)

theorem sum_mass (t s : ℝ) : ∑ i, mass t s i = 1 := by
  simp [mass, Fin.sum_univ_three]
  ring

def sample {N : ℕ} (ζ : ℂ) (p : Fin 3 → Fin N) (t s : ℝ) (i : Fin 3) : ℂ :=
  (Real.sqrt (mass t s i) : ℂ) * ζ ^ (p i).val

theorem continuous_sample {N : ℕ} (ζ : ℂ) (p : Fin 3 → Fin N) :
    Continuous fun q : ℝ × ℝ => sample ζ p q.1 q.2 := by
  apply continuous_pi fun i => ?_
  have h : Continuous fun q : ℝ × ℝ => mass q.1 q.2 i := by
    fin_cases i <;> simp [mass] <;> fun_prop
  exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp h)).mul continuous_const

theorem sample_unit {N : ℕ} (hN : N ≠ 0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (p : Fin 3 → Fin N) {t s : ℝ} (ht : t ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) :
    (∑ i, ‖sample ζ p t s i‖ ^ 2) = 1 := by
  have h := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hN
  simp only [sample, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, h, one_pow, mul_one, sq_abs,
    Real.sq_sqrt (mass_nonneg ht hs _)]
  exact sum_mass t s

def radial (f : ℝ → ℝ → ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (2 * (1 - (t : ℂ))) * ∫ s in (0 : ℝ)..1, f t s

theorem norm_radial_le (f : ℝ → ℝ → ℂ) {B : ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖f t s‖ ≤ B) : ‖radial f‖ ≤ B := by
  unfold radial
  have hcont : Continuous (fun t : ℝ => (2 * (1-t)) * B) := by fun_prop
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, (2 * (1-t)) * B := by
      apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _ (hcont.intervalIntegrable 0 1)
      refine Filter.Eventually.of_forall fun t ht => ?_
      have hw : 0 ≤ 2 * (1 - t) := mul_nonneg (by norm_num) (sub_nonneg.mpr ht.2)
      have hc : ‖2 * (1 - (t : ℂ))‖ = 2 * (1 - t) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_ofNat,
          ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
      rw [norm_mul, hc]
      apply mul_le_mul_of_nonneg_left _ hw
      simpa using (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (f := f t)
        (fun s hs => by
          rw [Set.uIoc_of_le zero_le_one] at hs
          exact h t ⟨ht.1.le, ht.2⟩ s ⟨hs.1.le, hs.2⟩))
    _ = B := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1)
          (show IntervalIntegrable (fun t : ℝ => t) volume 0 1 from continuous_id.intervalIntegrable 0 1)]
      norm_num [integral_id]

theorem phase_sum {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {a b : ℕ}
    (ha : a < N) (hb : b < N) :
    (∑ j : Fin N, (conj (ζ ^ j.val))^a * (ζ ^ j.val)^b) = if a = b then (N : ℂ) else 0 := by
  have hn : N ≠ 0 := by omega
  have hz : ζ ≠ 0 := hζ.ne_zero hn
  have hnζ := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hn
  let q := ζ ^ b / ζ ^ a
  have he (j : Fin N) : (conj (ζ ^ j.val))^a * (ζ ^ j.val)^b = q ^ j.val := by
    simp only [map_pow, ← Complex.inv_eq_conj hnζ, q, div_eq_mul_inv, ← inv_pow, mul_pow, ← pow_mul]
    rw [Nat.mul_comm j.val a, Nat.mul_comm j.val b, mul_comm]
  simp_rw [he]
  by_cases hab : a = b
  · simp [q, hab, hz]
  · have hq : q ≠ 1 := fun hh => hab (hζ.pow_inj ha hb ((div_eq_one_iff_eq (pow_ne_zero _ hz)).mp hh).symm)
    have hp : q ^ N = 1 := by
      dsimp only [q]
      rw [div_pow, ← pow_mul, ← pow_mul, mul_comm a N, mul_comm b N,
        pow_mul, pow_mul, hζ.pow_eq_one, one_pow, one_pow, div_one]
    rw [ite_eq_right hab, Fin.sum_univ_eq_sum_range]
    exact (mul_eq_zero.mp ((geom_sum_mul q N).trans (sub_eq_zero.mpr hp))).resolve_right (sub_ne_zero.mpr hq)

/-- The average has the norm bound of a probability average on the sampled unit vectors. -/
def avg (N : ℕ) (ζ : ℂ) (f : (Fin 3 → ℂ) → ℂ) : ℂ :=
  radial fun t s => (∑ p : Fin 3 → Fin N, f (sample ζ p t s)) / (N : ℂ)^3

theorem norm_avg_le {N : ℕ} (hN : N ≠ 0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (f : (Fin 3 → ℂ) → ℂ) {B : ℝ}
    (hf : ∀ u, (∑ i, ‖u i‖^2) = 1 → ‖f u‖ ≤ B) : ‖avg N ζ f‖ ≤ B := by
  apply norm_radial_le
  intro t ht s hs
  rw [norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ p : Fin 3 → Fin N, ‖f (sample ζ p t s)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 3 → Fin N, B := sum_le_sum fun p _ => hf _ (sample_unit hN hζ p ht hs)
    _ = _ := by simp [mul_comm]

theorem avg_const_mul (N : ℕ) (ζ c : ℂ) (f : (Fin 3 → ℂ) → ℂ) :
    avg N ζ (fun u => c * f u) = c * avg N ζ f := by
  unfold avg radial
  simp_rw [← mul_sum, mul_div_assoc, intervalIntegral.integral_const_mul]
  simp_rw [mul_left_comm (2 * (1 - (_ : ℂ))) c, intervalIntegral.integral_const_mul]

theorem avg_add (N : ℕ) (ζ : ℂ) {f g : (Fin 3 → ℂ) → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    avg N ζ (fun u => f u + g u) = avg N ζ f + avg N ζ g := by
  let F (q : ℝ × ℝ) := (∑ p : Fin 3 → Fin N, f (sample ζ p q.1 q.2)) / (N : ℂ)^3
  let H (q : ℝ × ℝ) := (∑ p : Fin 3 → Fin N, g (sample ζ p q.1 q.2)) / (N : ℂ)^3
  have hF : Continuous F := (continuous_finsetSum _ fun p _ => hf.comp (continuous_sample ζ p)).div_const _
  have hH : Continuous H := (continuous_finsetSum _ fun p _ => hg.comp (continuous_sample ζ p)).div_const _
  have hint (A : ℝ × ℝ → ℂ) (hA : Continuous A) :
      Continuous fun t : ℝ => 2 * (1 - (t : ℂ)) * ∫ s in (0 : ℝ)..1, A (t, s) := by
    have hh := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun t s => A (t, s)) hA 0 1
    fun_prop
  have hi (t : ℝ) :
      (∫ s in (0 : ℝ)..1, F (t, s) + H (t, s)) =
        (∫ s in (0 : ℝ)..1, F (t, s)) + ∫ s in (0 : ℝ)..1, H (t, s) :=
    intervalIntegral.integral_add ((hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
      ((hH.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
  simp only [avg, radial, sum_add_distrib, add_div]
  change (∫ t in (0 : ℝ)..1, 2 * (1 - (t : ℂ)) * ∫ s in (0 : ℝ)..1, F (t, s) + H (t, s)) = _
  simp_rw [hi, mul_add]
  exact intervalIntegral.integral_add ((hint F hF).intervalIntegrable 0 1) ((hint H hH).intervalIntegrable 0 1)

theorem avg_sum {ι : Type*} (N : ℕ) (ζ : ℂ) (S : Finset ι) (f : ι → (Fin 3 → ℂ) → ℂ)
    (hf : ∀ i ∈ S, Continuous (f i)) : avg N ζ (fun u => ∑ i ∈ S, f i u) = ∑ i ∈ S, avg N ζ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [avg, radial]
  | @insert i S hi ih =>
    simp_rw [sum_insert hi]
    have hS : ∀ j ∈ S, Continuous (f j) := fun j hj => hf j (mem_insert_of_mem hj)
    rw [avg_add N ζ (hf i (mem_insert_self _ _)) (continuous_finsetSum S hS), ih hS]

private theorem radial_congr {f g : ℝ → ℝ → ℂ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, f t s = g t s) :
    radial f = radial g := by
  unfold radial
  apply intervalIntegral.integral_congr
  intro t ht
  apply congrArg (fun x : ℂ => 2 * (1 - (t : ℂ)) * x)
  apply intervalIntegral.integral_congr
  intro s hs
  exact h t (by simpa using ht) s (by simpa using hs)

private theorem radial_mass_moment (a : Fin 3 → ℕ) :
    radial (fun t s => ∏ i, (mass t s i : ℂ) ^ a i) =
      2 * (∏ i, (a i).factorial : ℂ) / ((∑ i, a i) + 2).factorial := by
  have he (t s : ℝ) : (∏ i, (mass t s i : ℂ)^a i) =
      ((t : ℂ)^a 0 * (1 - (t : ℂ))^(a 1 + a 2)) * ((s : ℂ)^a 1 * (1 - (s : ℂ))^a 2) := by
    simp [Fin.prod_univ_three, mass, mul_pow, pow_add]
    ring
  simp only [radial, he, intervalIntegral.integral_const_mul]
  let k : ℂ := ∫ s in (0 : ℝ)..1, (s : ℂ)^a 1 * (1 - (s : ℂ))^a 2
  change (∫ t in (0 : ℝ)..1, 2 * (1 - (t : ℂ)) * (((t : ℂ)^a 0 *
    (1 - (t : ℂ))^(a 1 + a 2)) * k)) = _
  have hfun (t : ℝ) : 2 * (1 - (t : ℂ)) * (((t : ℂ)^a 0 * (1 - (t : ℂ))^(a 1 + a 2)) * k) =
      (2 * k) * ((t : ℂ)^a 0 * (1 - (t : ℂ))^(a 1 + a 2 + 1)) := by rw [pow_succ]; ring
  simp_rw [hfun, intervalIntegral.integral_const_mul, beta_nat]
  dsimp only [k]
  rw [beta_nat, Fin.prod_univ_three, Fin.sum_univ_three]
  rw [show a 0 + (a 1 + a 2 + 1) + 1 = a 0 + a 1 + a 2 + 2 by omega]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a 1 + a 2 + 1)),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a 0 + a 1 + a 2 + 2))]

/-- A balanced coordinate monomial has the simplex moment; an unbalanced one
has zero average. The phase order only needs to exceed each exponent. -/
theorem avg_monomial {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (a b : Fin 3 → ℕ) (ha : ∀ i, a i < N) (hb : ∀ i, b i < N) :
    avg N ζ (fun u => ∏ i, (conj (u i)) ^ a i * (u i) ^ b i) =
      if a = b then 2 * (∏ i, (a i).factorial : ℂ) / ((∑ i, a i) + 2).factorial else 0 := by
  have hn : (N : ℂ)^3 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := ha 0; omega))
  have phase (t s : ℝ) :
      (∑ p : Fin 3 → Fin N, ∏ i, (conj (sample ζ p t s i)) ^ a i * (sample ζ p t s i) ^ b i) =
        (∏ i, (Real.sqrt (mass t s i) : ℂ) ^ (a i + b i)) *
          ∏ i, if a i = b i then (N : ℂ) else 0 := by
    simp only [sample, map_mul, Complex.conj_ofReal, mul_pow]
    calc
      _ = ∑ p : Fin 3 → Fin N, (∏ i, (Real.sqrt (mass t s i) : ℂ) ^ (a i + b i)) *
          ∏ i, (conj (ζ ^ (p i).val))^a i * (ζ ^ (p i).val)^b i := by
        refine sum_congr rfl fun p _ => ?_
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun i _ => ?_
        rw [pow_add]; ring
      _ = _ := by
        rw [← mul_sum, ← Fintype.prod_sum (fun i (p : Fin N) => (conj (ζ ^ p.val))^a i * (ζ ^ p.val)^b i)]
        simp_rw [phase_sum hζ (ha _) (hb _)]
  unfold avg
  simp_rw [phase]
  by_cases hab : a = b
  · subst b
    rw [ite_eq_left rfl, ← radial_mass_moment a]
    apply radial_congr
    intro t ht s hs
    simp only [ite_true, prod_const, card_univ, Fintype.card_fin, mul_div_cancel_right₀ _ hn, ← two_mul]
    refine prod_congr rfl fun i _ => ?_
    rw [pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt (mass_nonneg ht hs i)]
  · obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra! h
      exact hab (funext h)
    rw [ite_eq_right hab]
    have hz : (∏ i, if a i = b i then (N : ℂ) else 0) = 0 :=
      prod_eq_zero (mem_univ i) (ite_eq_right hi)
    simp [hz, radial]

#print axioms TotalProduct.ThreeAverage.norm_avg_le
#print axioms TotalProduct.ThreeAverage.avg_monomial

end TotalProduct.ThreeAverage
