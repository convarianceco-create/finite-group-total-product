module

public import Proof.WGIcosahedralAnalytic

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Integrate the icosahedral bound and discharge the last global estimate. -/
noncomputable section

open Set MeasureTheory MvPolynomial
open scoped Interval

namespace TP144.Qu.Icosahedral
open HalfTurn

private def normalSample (t θ : ℝ) : ℝ :=
  halfSquare (squareSample t θ 0) (squareSample t θ 1) (squareSample t θ 2)

private def sampleEval (p : SquarePoly) (t θ : ℝ) : ℂ :=
  eval (fun i => (squareSample t θ i : ℂ)) p

private theorem sampleEval_continuous (p : SquarePoly) : Continuous (Function.uncurry (sampleEval p)) := by
  apply (MvPolynomial.continuous_eval p).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp [squareSample] <;> fun_prop

private theorem normalSample_continuous : Continuous (Function.uncurry normalSample) := by
  unfold normalSample halfSquare halfOrbit discriminant Function.uncurry
  simp only [squareSample_zero,squareSample_one,squareSample_two]
  fun_prop

private theorem sample_normal_eval (t θ : ℝ) :
    sampleEval halfPoly t θ = (normalSample t θ : ℂ) := by
  have h : (fun i => (squareSample t θ i : ℂ)) =
      ![(squareSample t θ 0 : ℂ),(squareSample t θ 1 : ℂ),(squareSample t θ 2 : ℂ)] := by
    funext i; fin_cases i <;> rfl
  rw [sampleEval,h,halfPoly_eval]
  rfl

private theorem normalSample_integral :
    (2 / Real.pi) * (∫ t in (0:ℝ)..1, ∫ θ in (0:ℝ)..(Real.pi/2), normalSample t θ) =
      1/1203362940780 := by
  have h := moment_eq_squareAverage halfPoly
  rw [halfMoment,squareAverage] at h
  change (1/1203362940780 : ℂ) = 2/(Real.pi : ℂ) *
    (∫ t in (0:ℝ)..1, ∫ θ in (0:ℝ)..(Real.pi/2), sampleEval halfPoly t θ) at h
  simp_rw [sample_normal_eval,intervalIntegral.integral_ofReal] at h
  apply Complex.ofReal_injective
  push_cast
  exact h.symm

private theorem prefactor (r : ℕ) (hr : 1 ≤ r) :
    (120*(r:ℝ)+1) * (1/5)^(r-1) ≤ 121 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  simp only [Nat.add_sub_cancel_left]
  induction s with
  | zero => norm_num
  | succ s ih =>
    have h : (120*(1+(s:ℝ)+1)+1)*(1/5) ≤ 120*(1+(s:ℝ))+1 := by
      linarith [Nat.cast_nonneg (α := ℝ) s]
    calc
      _ = ((120*(1+(s:ℝ)+1)+1)*(1/5))*(1/5)^s := by push_cast; rw [pow_succ]; ring
      _ ≤ (120*(1+(s:ℝ))+1)*(1/5)^s := mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ 121 := by simpa only [Nat.cast_add,Nat.cast_one] using ih

theorem scaledMomentPoly_norm_bound (r : ℕ) (hr : 0 < r) :
    ‖moment true (scaledMomentPoly r)‖ ≤ 188/1000 := by
  let p := scaledMomentPoly r
  let c : ℝ := 121*axisScale
  have hpi : 0 ≤ Real.pi/2 := by positivity
  have hscale : 0 ≤ axisScale := by unfold axisScale angleFactor; positivity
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
    have h := scaledMomentPoly_bound r x y z hx hy hz hsum
    let W : ℝ := axisScale*halfSquare x y z
    have hW : 0 ≤ W := mul_nonneg hscale (halfSquare_nonneg x y z hx hy hz)
    have hW' : W ≤ 1/5 := by
      calc
        _ ≤ axisScale*(200000/(2:ℝ)^51) :=
          mul_le_mul_of_nonneg_left (halfSquare_bound x y z hx hy hz hsum) hscale
        _ ≤ _ := by norm_num [axisScale,angleFactor]
    have hPow : W^r ≤ W*(1/5)^(r-1) := by
      conv_lhs => rw [show r = 1+(r-1) by omega,pow_add,pow_one]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW hW' _) hW
    calc
      _ ≤ (120*(r:ℝ)+1)*W^r := h
      _ ≤ (120*(r:ℝ)+1)*(W*(1/5)^(r-1)) := mul_le_mul_of_nonneg_left hPow (by positivity)
      _ = ((120*(r:ℝ)+1)*(1/5)^(r-1))*W := by ring
      _ ≤ 121*W := mul_le_mul_of_nonneg_right (prefactor r hr) hW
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
  change (2/Real.pi)*‖∫ t in (0:ℝ)..1, ∫ θ in (0:ℝ)..(Real.pi/2), sampleEval p t θ‖ ≤ _
  calc
    _ ≤ (2/Real.pi)*(∫ t in (0:ℝ)..1, ∫ θ in (0:ℝ)..(Real.pi/2), c*normalSample t θ) :=
      mul_le_mul_of_nonneg_left hOuter (by positivity)
    _ = c*(1/1203362940780) := by
      simp_rw [intervalIntegral.integral_const_mul]
      rw [mul_left_comm,normalSample_integral]
    _ ≤ _ := by norm_num [c,axisScale,angleFactor]

open TotalProduct Polar

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem load_of_projective_alternating_five (Y : Irrep G) (hd : Y.d = 2)
    (e : Nonempty ((G ⧸ Y.scalarSubgroup) ≃* alternatingGroup (Fin 5))) : load Y ≤ 188/1000 := by
  obtain ⟨e⟩ := e
  obtain ⟨r,hr,hn,hb⟩ := norm_bias_eq_pair_of_alternating_five Y hd e
  rw [alphabet_even,scaledTrace_pair_square_moment _ (squaredAlphabet_homogeneous r),norm_mul,
    norm_mul,Complex.norm_ofNat,Complex.norm_natCast] at hb
  have hh : ‖Y.bias‖ = ‖moment true (squareDirection (traceAmplitude (60*r) (squaredAlphabet r)))‖ := by
    rw [hb]
    field_simp
  have hs : scale (2*(60*r)) = (3:ℝ)^(45*r) := by
    unfold scale
    rw [← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  rw [load,hn,hs,hh]
  have hm := scaledMomentPoly_norm_bound r hr
  rw [scaledMomentPoly,C_mul',map_smul,smul_eq_mul,norm_mul,norm_pow,Complex.norm_ofNat] at hm
  exact hm

end TP144.Qu.Icosahedral

namespace TotalProduct
open TP144
universe u
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]

theorem estimates_all : Estimates G :=
  estimates_of_projective_alternating_five_bound fun Y hd e =>
    (Qu.Icosahedral.load_of_projective_alternating_five Y hd e).trans (by norm_num)

theorem global_sharp :
    (3:ℝ)^(3*Fintype.card G) * D G^8 ≤ Cstar^8 ∧
    (score G = Cstar ↔ ∃ c t : Bool, Nonempty (G ≃* W c t)) ∧
    (Fintype.card G ≠ 144 → score G < 2021551/1000000) :=
  global_of_estimates estimates_all

theorem score_le_Cstar : score G ≤ Cstar :=
  upper_iff.mp (global_sharp (G := G)).1

theorem unique_max_of_sharp (h : score G = Cstar) :
    ∀ y : G, allowed y → (point y = D G ↔ y = 1) :=
  (candidates_maximize spin_computation rot_computation ((global_sharp (G := G)).2.1.mp h)).2

theorem least_score_bound :
    IsLeast {b : ℝ | ∀ (K : Type) [Group K] [Fintype K] [DecidableEq K], score K ≤ b} Cstar :=
  least_of_estimates (fun _ _ _ _ => estimates_all)

end TotalProduct

#print axioms TP144.Qu.Icosahedral.load_of_projective_alternating_five
#print axioms TotalProduct.estimates_all
#print axioms TotalProduct.global_sharp
#print axioms TotalProduct.score_le_Cstar
#print axioms TotalProduct.unique_max_of_sharp
#print axioms TotalProduct.least_score_bound
