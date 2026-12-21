module

public import Proof.WGSpinMoments
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Angular factorial moments on the first quadrant of a circle. -/
noncomputable section
namespace TP144.Qu
open intervalIntegral

def angularKernel (a b : ℕ) (t : ℝ) : ℝ := (Real.cos t)^(2*a) * (Real.sin t)^(2*b)

def angularMoment (a b : ℕ) : ℝ := ∫ t in (0 : ℝ)..(Real.pi/2), angularKernel a b t

theorem angularKernel_continuous (a b : ℕ) : Continuous (angularKernel a b) := by
  unfold angularKernel
  fun_prop

private theorem angularMoment_split (a b : ℕ) :
    angularMoment a b = angularMoment (a+1) b + angularMoment a (b+1) := by
  unfold angularMoment
  rw [← integral_add ((angularKernel_continuous (a+1) b).intervalIntegrable _ _)
    ((angularKernel_continuous a (b+1)).intervalIntegrable _ _)]
  apply integral_congr
  intro t _
  simp only [angularKernel, show 2*(a+1)=2*a+2 by omega, show 2*(b+1)=2*b+2 by omega, pow_add]
  linear_combination -(Real.cos t)^(2*a)*(Real.sin t)^(2*b) * Real.sin_sq_add_cos_sq t

private theorem angularMoment_deriv (a b : ℕ) :
    (2*(b : ℝ)+1)*angularMoment (a+1) b = (2*(a : ℝ)+1)*angularMoment a (b+1) := by
  let f (t : ℝ) := (Real.cos t)^(2*a+1) * (Real.sin t)^(2*b+1)
  let df (t : ℝ) := (2*(b : ℝ)+1)*angularKernel (a+1) b t - (2*(a : ℝ)+1)*angularKernel a (b+1) t
  have hd (t : ℝ) : HasDerivAt f (df t) t := by
    have hg := ((Real.hasDerivAt_cos t).pow (2*a+1)).mul ((Real.hasDerivAt_sin t).pow (2*b+1))
    convert hg using 1
    simp [df, angularKernel, Nat.cast_mul, show 2*(a+1) = (2*a+1)+1 by omega,
      show 2*(b+1) = (2*b+1)+1 by omega, pow_succ (Real.cos t) (2*a+1),
      pow_succ (Real.sin t) (2*b+1)]
    ring
  have hdf : Continuous df := ((angularKernel_continuous (a+1) b).const_mul _).sub
    ((angularKernel_continuous a (b+1)).const_mul _)
  have hh := integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hdf.intervalIntegrable 0 (Real.pi/2))
  have h₁ : f (Real.pi/2) = 0 := by simp [f, pow_succ]
  have h₀ : f 0 = 0 := by simp [f, pow_succ]
  rw [h₁, h₀, sub_zero] at hh
  change (∫ t in (0:ℝ)..(Real.pi/2), (2*(b : ℝ)+1)*angularKernel (a+1) b t -
    (2*(a : ℝ)+1)*angularKernel a (b+1) t) = 0 at hh
  rw [integral_sub ((angularKernel_continuous (a+1) b).const_mul _ |>.intervalIntegrable _ _)
    ((angularKernel_continuous a (b+1)).const_mul _ |>.intervalIntegrable _ _),
    integral_const_mul, integral_const_mul] at hh
  exact sub_eq_zero.mp hh

private theorem angularMoment_succ_left (a b : ℕ) :
    2*((a : ℝ)+b+1)*angularMoment (a+1) b = (2*(a : ℝ)+1)*angularMoment a b := by
  linear_combination angularMoment_deriv a b - (2*(a : ℝ)+1)*angularMoment_split a b

private theorem angularMoment_succ_right (a b : ℕ) :
    2*((a : ℝ)+b+1)*angularMoment a (b+1) = (2*(b : ℝ)+1)*angularMoment a b := by
  linear_combination -angularMoment_deriv a b - (2*(b : ℝ)+1)*angularMoment_split a b

private def angularValue (a b : ℕ) : ℝ :=
  (Real.pi/2) * (oddProduct a : ℝ) * (oddProduct b : ℝ) / (2^(a+b) * ((a+b).factorial : ℝ))

private theorem angularValue_succ_left (a b : ℕ) :
    2*((a : ℝ)+b+1)*angularValue (a+1) b = (2*(a : ℝ)+1)*angularValue a b := by
  unfold angularValue
  rw [show a+1+b = a+b+1 by omega, oddProduct_succ a, pow_succ, Nat.factorial_succ]
  push_cast
  have h : ((a : ℝ)+b+1) ≠ 0 := by positivity
  have hp : ((a+b).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (a+b)
  field_simp [h, hp]

private theorem angularValue_symm (a b : ℕ) : angularValue a b = angularValue b a := by
  unfold angularValue
  rw [Nat.add_comm b a]
  ring

theorem angularMoment_eq (a b : ℕ) : angularMoment a b =
    (Real.pi/2) * (oddProduct a : ℝ) * (oddProduct b : ℝ) / (2^(a+b) * ((a+b).factorial : ℝ)) := by
  change angularMoment a b = angularValue a b
  induction a generalizing b with
  | zero =>
    induction b with
    | zero => simp [angularMoment, angularKernel, angularValue]
    | succ b ih =>
      have hn : (2*((0 : ℝ)+(b : ℝ)+1)) ≠ 0 := by positivity
      apply mul_left_cancel₀ hn
      have hh := angularMoment_succ_right 0 b
      simp only [Nat.cast_zero] at hh
      rw [hh, ih]
      simpa only [Nat.cast_zero, add_zero, zero_add, ← angularValue_symm 0 b,
        ← angularValue_symm 0 (b+1)] using (angularValue_succ_left b 0).symm
  | succ a ih =>
    have hn : (2*((a : ℝ)+(b : ℝ)+1)) ≠ 0 := by positivity
    apply mul_left_cancel₀ hn
    rw [angularMoment_succ_left, angularValue_succ_left, ih]

end TP144.Qu

#print axioms TP144.Qu.angularMoment_eq
