module

public import Proof.WGDihedralSmall

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Uniform bounds for dihedral projective quotients with at least eight rotations and reflections. -/
noncomputable section
open Set MeasureTheory
open scoped Interval
namespace TotalProduct.Dihedral

private def quartic (u : ℝ) : ℝ := u^4+(1-u)^4
private def twoRoot : ℝ := (2 : ℝ) ^ (1/2 : ℝ)

private theorem twoRoot_sq : twoRoot^2 = 2 := by
  unfold twoRoot
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    show (1/2 : ℝ)*(2:ℕ) = ((1:ℕ):ℝ) by norm_num, Real.rpow_natCast, pow_one]

private theorem quartic_nonneg (u : ℝ) : 0 ≤ quartic u := by
  unfold quartic
  have h (x : ℝ) : 0 ≤ x^4 := by rw [show 4=2*2 by decide, pow_mul]; positivity
  exact add_nonneg (h u) (h (1-u))

private theorem quartic_in_radial (u : ℝ) :
    quartic u = 1-4*radialVariable u+2*radialVariable u^2 := by
  unfold quartic radialVariable
  ring

private theorem quartic_sup {v : ℝ} (hv : 0 ≤ v) (hV : v ≤ 1/4) :
    27*v^2*(1-4*v+2*v^2) ≤ 8/25 := by
  have hh := mul_nonneg (sq_nonneg (v-1/5))
    (mul_nonneg hv (by linarith : 0 ≤ 16/5-2*v))
  nlinarith only [hh,sq_nonneg (v-8/45)]

private theorem central_step (r : ℕ) : Nat.centralBinom (r+1) ≤ 4 * Nat.centralBinom r := by
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < r+1 by omega)
  rw [Nat.succ_mul_centralBinom_succ, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem central_bound (r : ℕ) (hr : 0 < r) : Nat.centralBinom r ≤ 2*4^(r-1) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction s with
  | zero => decide
  | succ s ih =>
    calc
      _ ≤ 4*Nat.centralBinom (1+s) := central_step (1+s)
      _ ≤ 4*(2*4^(1+s-1)) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [show 1+(s+1)-1 = (1+s-1)+1 by omega, pow_succ]; ring

private theorem central_scaled {m r : ℕ} (hm : 4 ≤ m) (hr : 0 < r) :
    ((2*r).choose r : ℝ) ≤ 2*twoRoot^(m*r-4) := by
  have hC : ((2*r).choose r : ℝ) ≤ 2*(4:ℝ)^(r-1) := by
    exact_mod_cast (by simpa only [Nat.centralBinom_eq_two_mul_choose] using central_bound r hr)
  have h4 : twoRoot^4 = 4 := by rw [show 4 = 2*2 by decide, pow_mul, twoRoot_sq]; norm_num
  have hroot : 1 ≤ twoRoot := by unfold twoRoot; exact Real.one_le_rpow (by norm_num) (by norm_num)
  have hmr : 4*r ≤ m*r := Nat.mul_le_mul_right r hm
  calc
    _ ≤ 2*(4:ℝ)^(r-1) := hC
    _ = 2*twoRoot^(4*(r-1)) := by rw [pow_mul,h4]
    _ ≤ _ := by gcongr; omega

private def baseIntegrand (u : ℝ) : ℝ := radialScale^4 * radialVariable u^3 * quartic u^2

private theorem baseIntegrand_nonneg {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    0 ≤ baseIntegrand u :=
  mul_nonneg (mul_nonneg (pow_nonneg radialScale_pos.le _) (pow_nonneg (radialVariable_bounds hu).1 _))
    (sq_nonneg _)

private theorem base_integral :
    (∫ u in (0 : ℝ)..1, baseIntegrand u) = 5913/20020 := by
  have hform (u : ℝ) : baseIntegrand u = 729 * (u^11*(1-u)^3 + 2*(u^7*(1-u)^7) + u^3*(1-u)^11) := by
    have hs : radialScale^4 = 729 := by
      rw [show 4 = 2*2 by decide, pow_mul, radialScale_sq]
      norm_num
    unfold baseIntegrand radialVariable quartic
    rw [hs]
    ring
  simp_rw [hform]
  have hc₁ : Continuous fun u : ℝ => u^11 * (1-u)^3 := by fun_prop
  have hc₂ : Continuous fun u : ℝ => u^7 * (1-u)^7 := by fun_prop
  have hc₃ : Continuous fun u : ℝ => u^3 * (1-u)^11 := by fun_prop
  have hc₂' := hc₂.const_mul (2:ℝ)
  have hadd₁ : (∫ u in (0:ℝ)..1, u^11*(1-u)^3 + 2*(u^7*(1-u)^7) + u^3*(1-u)^11) =
      (∫ u in (0:ℝ)..1, u^11*(1-u)^3 + 2*(u^7*(1-u)^7)) +
        (∫ u in (0:ℝ)..1, u^3*(1-u)^11) :=
    intervalIntegral.integral_add ((hc₁.add hc₂').intervalIntegrable _ _) (hc₃.intervalIntegrable _ _)
  have hadd₂ : (∫ u in (0:ℝ)..1, u^11*(1-u)^3 + 2*(u^7*(1-u)^7)) =
      (∫ u in (0:ℝ)..1, u^11*(1-u)^3) + (∫ u in (0:ℝ)..1, 2*(u^7*(1-u)^7)) :=
    intervalIntegral.integral_add (hc₁.intervalIntegrable _ _) (hc₂'.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul,
    hadd₁, hadd₂,
    intervalIntegral.integral_const_mul, beta_nat_real, beta_nat_real, beta_nat_real]
  norm_num [Nat.factorial]

private theorem quartic_controls {m : ℕ} (hm : 4 ≤ m) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (w : ℝ) (hw : 0 ≤ w) (hw₄ : w^4 = quartic u) :
    |diagonalValue m u| ≤ w^m := by
  have h₀ := hu.1
  have h₁ : 0 ≤ 1-u := sub_nonneg.mpr hu.2
  have hp₁ : u ≤ w := (pow_le_pow_iff_left₀ h₀ hw (by decide : (4:ℕ) ≠ 0)).mp
    (hw₄.symm ▸ le_add_of_nonneg_right (pow_nonneg h₁ 4))
  have hp₂ : 1-u ≤ w := (pow_le_pow_iff_left₀ h₁ hw (by decide : (4:ℕ) ≠ 0)).mp
    (hw₄.symm ▸ le_add_of_nonneg_left (pow_nonneg h₀ 4))
  have ht : |diagonalValue m u| ≤ u^m+(1-u)^m := by
    unfold diagonalValue
    have hh := abs_add_le (u^m) (-((-(1-u))^m))
    simp only [abs_pow, abs_of_nonneg h₀, abs_neg, abs_of_nonneg h₁] at hh
    simpa only [sub_eq_add_neg] using hh
  apply ht.trans
  rw [show m = 4+(m-4) by omega, pow_add, pow_add, pow_add]
  calc
    _ ≤ u^4*w^(m-4)+(1-u)^4*w^(m-4) :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hp₁ _) (pow_nonneg h₀ _))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ hp₂ _) (pow_nonneg h₁ _))
    _ = _ := by rw [← add_mul, hw₄]; rfl

private theorem dihedral_pointwise {m r : ℕ} (hm : 4 ≤ m) (hr : 0 < r) {u : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) :
    (scale (4*(m*r)) * (((2*r).choose r : ℝ) * (m*r)/2)) *
      (radialVariable u^(m*r-1) * diagonalValue m u^(2*r)) ≤
        ((m*r : ℕ) : ℝ) * (4/5)^(m*r-4) * baseIntegrand u := by
  let p := m*r
  have hp : 4 ≤ p := (by simpa using Nat.mul_le_mul_left 4 hr : 4 ≤ 4*r).trans
    (Nat.mul_le_mul_right _ hm)
  let v := radialVariable u
  obtain ⟨hv,hV⟩ := radialVariable_bounds hu
  let w := quartic u ^ (1/4 : ℝ)
  have hw : 0 ≤ w := Real.rpow_nonneg (quartic_nonneg _) _
  have hw₄ : w^4 = quartic u := by
    unfold w
    rw [← Real.rpow_natCast, ← Real.rpow_mul (quartic_nonneg _),
      show (1/4 : ℝ)*(4:ℕ) = ((1:ℕ):ℝ) by norm_num, Real.rpow_natCast, pow_one]
  have hpow : diagonalValue m u^(2*r) ≤ w^(2*p) := by
    have ht := quartic_controls hm hu w hw hw₄
    have he : diagonalValue m u^(2*r) = |diagonalValue m u|^(2*r) := by rw [pow_mul,pow_mul,sq_abs]
    rw [he, show 2*p = m*(2*r) by dsimp [p]; ring, pow_mul w]
    exact pow_le_pow_left₀ (abs_nonneg _) ht _
  let Z := radialScale * v * w^2
  have hZ : 0 ≤ Z := mul_nonneg (mul_nonneg radialScale_pos.le hv) (sq_nonneg _)
  have hZ₂ : Z^2 ≤ 8/25 := by
    unfold Z
    rw [mul_pow, mul_pow, radialScale_sq, ← pow_mul, show 2*2=4 by decide, hw₄, quartic_in_radial]
    exact quartic_sup hv hV
  have hroot : 0 ≤ twoRoot := by unfold twoRoot; positivity
  have hZroot : Z*twoRoot ≤ 4/5 := by
    apply (pow_le_pow_iff_left₀ (mul_nonneg hZ hroot) (by norm_num) two_ne_zero).mp
    rw [mul_pow,twoRoot_sq]
    linarith
  have hfac : radialScale^p * (v^(p-1) * w^(2*p)) = baseIntegrand u * Z^(p-4) := by
    have h8 : w^8 = quartic u^2 := by rw [show 8=4*2 by decide,pow_mul,hw₄]
    unfold baseIntegrand Z
    rw [← h8]
    conv_lhs =>
      rw [show p-1=3+(p-4) by omega, show 2*p=8+2*(p-4) by omega, pow_add v, pow_add w,
        pow_mul w]
      conv in radialScale^p => rw [show p = 4+(p-4) by omega,pow_add]
    change _ = radialScale^4 * v^3 * w^8 * (radialScale*v*w^2)^(p-4)
    simp only [mul_pow]
    ring
  have hn : 0 ≤ radialScale^p * (v^(p-1) * diagonalValue m u^(2*r)) := by
    rw [pow_mul (diagonalValue m u)]
    exact mul_nonneg (pow_nonneg radialScale_pos.le _) (mul_nonneg (pow_nonneg hv _) (pow_nonneg (sq_nonneg _) _))
  have hle : radialScale^p * (v^(p-1) * diagonalValue m u^(2*r)) ≤ baseIntegrand u * Z^(p-4) := by
    rw [← hfac]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (pow_nonneg hv _))
      (pow_nonneg radialScale_pos.le _)
  have hP : 0 ≤ (p : ℝ) / 2 := by positivity
  have hc : ((2*r).choose r : ℝ) ≤ 2*twoRoot^(p-4) := central_scaled hm hr
  have hcast : (m : ℝ) * (r : ℝ) = (p : ℝ) := (Nat.cast_mul m r).symm
  rw [scale_at_four_mul,hcast]
  change (radialScale^p * (((2*r).choose r : ℝ) * (p : ℝ)/2)) *
      (v^(p-1) * diagonalValue m u^(2*r)) ≤ (p : ℝ) * (4/5)^(p-4) * baseIntegrand u
  calc
    _ = ((p : ℝ)/2) * (((2*r).choose r : ℝ) *
        (radialScale^p * (v^(p-1)*diagonalValue m u^(2*r)))) := by ring
    _ ≤ ((p : ℝ)/2) * ((2*twoRoot^(p-4))*(baseIntegrand u*Z^(p-4))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul hc hle hn
        (mul_nonneg (by norm_num) (pow_nonneg hroot _))) hP
    _ = ((p : ℝ) * baseIntegrand u) * (Z*twoRoot)^(p-4) := by rw [mul_pow]; ring
    _ ≤ ((p : ℝ) * baseIntegrand u) * (4/5)^(p-4) := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hZ hroot) hZroot _)
        (mul_nonneg (by positivity) (baseIntegrand_nonneg hu))
    _ = _ := by ring

private theorem geometric_factor (p : ℕ) (hp : 4 ≤ p) : (p : ℝ)*(4/5)^(p-4) ≤ 4 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hp
  clear hp
  simp only [Nat.add_sub_cancel_left]
  induction s with
  | zero => norm_num
  | succ s ih =>
    have h : ((4:ℝ)+s+1)*(4/5) ≤ 4+s := by linarith [Nat.cast_nonneg (α := ℝ) s]
    calc
      _ = (((4:ℝ)+s+1)*(4/5))*(4/5)^s := by push_cast; rw [pow_succ]; ring
      _ ≤ ((4:ℝ)+s)*(4/5)^s := mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ _ := by exact_mod_cast ih

theorem dihedral_large_m (m r : ℕ) (hm : 4 ≤ m) (hr : 0 < r) :
    radialLoad m r ≤ 5913/5005 := by
  unfold radialLoad radialMass
  rw [← intervalIntegral.integral_const_mul]
  have hi := intervalIntegral.integral_mono_on (a := (0:ℝ)) (b := 1) (μ := volume) (by norm_num)
    ((show Continuous (fun u : ℝ => (scale (4*(m*r)) * (((2*r).choose r : ℝ) * (m*r)/2)) *
      (radialVariable u^(m*r-1)*diagonalValue m u^(2*r))) by unfold radialVariable diagonalValue; fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun u : ℝ => ((m*r : ℕ) : ℝ)*(4/5)^(m*r-4)*baseIntegrand u)
      by unfold baseIntegrand radialVariable quartic; fun_prop).intervalIntegrable _ _)
    (fun _ hu => dihedral_pointwise hm hr hu)
  conv_rhs at hi => rw [intervalIntegral.integral_const_mul, base_integral]
  have hm' : 4 ≤ m*r := Nat.le_trans (by simpa using Nat.mul_le_mul_left 4 hr)
    (Nat.mul_le_mul_right _ hm)
  have h := geometric_factor (m*r) hm'
  linarith

end TotalProduct.Dihedral

#print axioms TotalProduct.Dihedral.dihedral_large_m

