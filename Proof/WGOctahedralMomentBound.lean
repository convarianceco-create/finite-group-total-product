module

public import Proof.WGOctahedralHalfTurn

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! A moment domination bound for octahedral letters, with explicit constants. -/
noncomputable section
open Set MeasureTheory MvPolynomial
open scoped Interval
namespace TP144.Qu.Octahedral

private def normalSample (t θ : ℝ) : ℝ :=
  halfTurnSquare (squareSample t θ 0) (squareSample t θ 1) (squareSample t θ 2)

private def sampleEval (p : SquarePoly) (t θ : ℝ) : ℂ :=
  eval (fun i => (squareSample t θ i : ℂ)) p

private theorem sampleEval_continuous (p : SquarePoly) : Continuous (Function.uncurry (sampleEval p)) := by
  apply (MvPolynomial.continuous_eval p).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp [squareSample] <;> fun_prop

private theorem sample_normal_eval (t θ : ℝ) :
    sampleEval halfTurnPoly t θ = (normalSample t θ : ℂ) := by
  simp only [sampleEval,halfTurnPoly,normalSample,halfTurnSquare,eval_mul,eval_C,eval_X,eval_pow,eval_sub]
  push_cast
  ring

private theorem normalSample_continuous : Continuous (Function.uncurry normalSample) := by
  unfold normalSample halfTurnSquare Function.uncurry
  simp only [squareSample_zero,squareSample_one,squareSample_two]
  fun_prop

private theorem normalSample_integral :
    (2 / Real.pi) * (∫ t in (0:ℝ)..1, ∫ θ in (0:ℝ)..(Real.pi/2), normalSample t θ) =
      1/9699690 := by
  have h := moment_eq_squareAverage halfTurnPoly
  rw [halfTurnMoment,squareAverage] at h
  change (1/9699690 : ℂ) = 2/(Real.pi : ℂ) *
    (∫ t in (0:ℝ)..1, ∫ θ in (0:ℝ)..(Real.pi/2), sampleEval halfTurnPoly t θ) at h
  simp_rw [sample_normal_eval,intervalIntegral.integral_ofReal] at h
  apply Complex.ofReal_injective
  push_cast
  exact h.symm

private theorem prefactor (r : ℕ) (hr : 1 ≤ r) :
    ((48*(r:ℝ)+1) * (21/100)^(r-1)) ≤ 49 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  simp only [Nat.add_sub_cancel_left]
  induction s with
  | zero => norm_num
  | succ s ih =>
    have h : (48*(1+(s:ℝ)+1)+1)*(21/100) ≤ 48*(1+(s:ℝ))+1 := by
      linarith [Nat.cast_nonneg (α := ℝ) s]
    calc
      _ = ((48*(1+(s:ℝ)+1)+1)*(21/100))*(21/100)^s := by push_cast; rw [pow_succ]; ring
      _ ≤ (48*(1+(s:ℝ))+1)*(21/100)^s := mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ _ := by simpa only [Nat.cast_add,Nat.cast_one] using ih

/-- A scaled trace polynomial with the octahedral pointwise bound has load at most
(0.672). The hypothesis uses the actual square-coordinate evaluation. -/
theorem norm_moment_le_of_axis_bound (r : ℕ) (hr : 0 < r) (p : SquarePoly)
    (hpoint : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x+y+z = 1 →
      ‖eval ![(x:ℂ),(y:ℂ),(z:ℂ)] p‖ ≤ (48*(r:ℝ)+1) * ((729/2)^2 * halfTurnSquare x y z)^r) :
    ‖moment true p‖ ≤ 672/1000 := by
  let c : ℝ := 49*(729/2)^2
  have hpi : 0 ≤ Real.pi/2 := by positivity
  have hbound (t θ : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖sampleEval p t θ‖ ≤ c*normalSample t θ := by
    let x := squareSample t θ 0
    let y := squareSample t θ 1
    let z := squareSample t θ 2
    have hx : 0 ≤ x := squareSample_nonneg ht θ 0
    have hy : 0 ≤ y := squareSample_nonneg ht θ 1
    have hz : 0 ≤ z := squareSample_nonneg ht θ 2
    have hsum : x+y+z = 1 := by simpa only [Fin.sum_univ_three] using squareSample_sum t θ
    have hv : (fun i => (squareSample t θ i : ℂ)) = ![(x:ℂ),(y:ℂ),(z:ℂ)] := by
      funext i
      fin_cases i <;> rfl
    change ‖eval (fun i => (squareSample t θ i : ℂ)) p‖ ≤ _
    rw [hv]
    have h := hpoint x y z hx hy hz hsum
    let W : ℝ := (729/2)^2 * halfTurnSquare x y z
    have hW : 0 ≤ W := mul_nonneg (by positivity) (halfTurnSquare_nonneg hx hy hz)
    have hW' : W ≤ 21/100 := scaled_halfTurnSquare_bound x y z hx hy hz hsum
    have hPow : W^r ≤ W * (21/100)^(r-1) := by
      conv_lhs => rw [show r = 1+(r-1) by omega,pow_add,pow_one]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW hW' _) hW
    calc
      _ ≤ (48*(r:ℝ)+1) * W^r := h
      _ ≤ (48*(r:ℝ)+1) * (W * (21/100)^(r-1)) := mul_le_mul_of_nonneg_left hPow (by positivity)
      _ = ((48*(r:ℝ)+1) * (21/100)^(r-1)) * W := by ring
      _ ≤ 49 * W := mul_le_mul_of_nonneg_right (prefactor r hr) hW
      _ = _ := by unfold W c normalSample x y z; ring
  have hAngular (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖∫ θ in (0:ℝ)..(Real.pi/2), sampleEval p t θ‖ ≤
      ∫ θ in (0:ℝ)..(Real.pi/2), c*normalSample t θ := by
    have hpθ := Continuous.uncurry_left t (sampleEval_continuous p)
    have hFθ := Continuous.uncurry_left t normalSample_continuous
    exact (intervalIntegral.norm_integral_le_integral_norm hpi).trans
      (intervalIntegral.integral_mono_on hpi (hpθ.norm.intervalIntegrable _ _)
        ((hFθ.const_mul c).intervalIntegrable _ _) (fun θ _ => hbound t θ ht))
  have hc₁ : Continuous (fun t : ℝ => ∫ θ in (0:ℝ)..(Real.pi/2), sampleEval p t θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (sampleEval_continuous p) _ _
  have hc₂ : Continuous (fun t : ℝ => ∫ θ in (0:ℝ)..(Real.pi/2), c*normalSample t θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (normalSample_continuous.const_mul c) _ _
  have hOuter :
      ‖∫ t in (0:ℝ)..1, ∫ θ in (0:ℝ)..(Real.pi/2), sampleEval p t θ‖ ≤
        ∫ t in (0:ℝ)..1, ∫ θ in (0:ℝ)..(Real.pi/2), c*normalSample t θ :=
    (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans
      (intervalIntegral.integral_mono_on (by norm_num) (hc₁.norm.intervalIntegrable _ _)
        (hc₂.intervalIntegrable _ _) hAngular)
  rw [moment_eq_squareAverage,squareAverage,norm_mul,norm_div,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  change (2/Real.pi) * ‖∫ t in (0:ℝ)..1, ∫ θ in (0:ℝ)..(Real.pi/2), sampleEval p t θ‖ ≤ _
  calc
    _ ≤ (2/Real.pi) * (∫ t in (0:ℝ)..1, ∫ θ in (0:ℝ)..(Real.pi/2), c*normalSample t θ) :=
      mul_le_mul_of_nonneg_left hOuter (by positivity)
    _ = c * (1/9699690) := by
      simp_rw [intervalIntegral.integral_const_mul]
      rw [mul_left_comm, normalSample_integral]
    _ ≤ _ := by unfold c; norm_num

end TP144.Qu.Octahedral

#print axioms TP144.Qu.Octahedral.norm_moment_le_of_axis_bound

