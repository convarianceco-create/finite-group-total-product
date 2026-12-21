module

public import Proof.WGSpinPolarCoordinates

@[expose] public section

/-! The exact normalization of the real kernel in the polar coordinates. -/
noncomputable section
namespace TP144.Qu

private theorem scale_kernel (k : ℕ) (s m j : ℝ) (hs : 0 ≤ s) :
    (3:ℝ)^(9*(k+1)) *
      (Real.sqrt s * s^k * m^(2*k+1) * ((1+22*((k:ℝ)+1))*m - 2*((k:ℝ)+1)*j)) =
    (16:ℝ)^(2*(k+1)) * (36*((k:ℝ)+1)*Real.sqrt 3) *
      ((Real.sqrt (27*s)*((27/16:ℝ)*m))^(2*k+1) *
        ((11/6+1/(12*((k:ℝ)+1)))*((27/16:ℝ)*m) - (9/32)*j)) := by
  have h₃ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hr : (0:ℝ) < (k:ℝ)+1 := by positivity
  have hsqrt : Real.sqrt (27*s) = (3*Real.sqrt 3)*Real.sqrt s := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 27), show (27:ℝ)=3^2*3 by norm_num,
      Real.sqrt_mul (sq_nonneg (3:ℝ)), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3)]
  have hpow : (Real.sqrt (27*s)*((27/16:ℝ)*m))^(2*k+1) =
      (3*Real.sqrt 3*(27:ℝ)^k*(27/16:ℝ)^(2*k+1)) * (Real.sqrt s * s^k * m^(2*k+1)) := by
    rw [mul_pow, pow_succ (Real.sqrt (27*s)) (2*k), pow_mul _ 2 k,
      Real.sq_sqrt (by positivity), hsqrt, mul_pow (27:ℝ) s, mul_pow (27/16:ℝ) m]
    ring
  have hamp : (1+22*((k:ℝ)+1))*m - 2*((k:ℝ)+1)*j =
      (64*((k:ℝ)+1)/9) * ((11/6+1/(12*((k:ℝ)+1)))*((27/16:ℝ)*m) - (9/32)*j) := by
    field_simp [hr.ne']
    ring
  have h16 : (16:ℝ)^(2*(k+1))*(27/16:ℝ)^(2*k+1) = 16*(27:ℝ)^(2*k+1) := by
    rw [show 2*(k+1) = (2*k+1)+1 by omega, pow_succ (16:ℝ), div_pow]
    field_simp
  have h27 : (27:ℝ)^k * (27:ℝ)^(2*k+1) = (3:ℝ)^(9*k)*27 := by
    rw [← pow_add, ← show (3:ℝ)^3 = 27 by norm_num, ← pow_mul,
      show 3*(k+(2*k+1)) = 9*k+3 by omega, pow_add]
  have hscale : (3:ℝ)^(9*(k+1))*(64*((k:ℝ)+1)/9) =
      (16:ℝ)^(2*(k+1))*(36*((k:ℝ)+1)*Real.sqrt 3)*
        (3*Real.sqrt 3*(27:ℝ)^k*(27/16:ℝ)^(2*k+1)) := by
    calc
      _ = (16:ℝ)*36*((k:ℝ)+1)*3*(Real.sqrt 3)^2*((27:ℝ)^k*(27:ℝ)^(2*k+1)) := by
        rw [h₃, h27, show 9*(k+1)=9*k+9 by omega, pow_add (3:ℝ)]
        norm_num
        ring
      _ = (36*((k:ℝ)+1)*3*(Real.sqrt 3)^2*(27:ℝ)^k) * (16*(27:ℝ)^(2*k+1)) := by ring
      _ = _ := by rw [← h16]; ring
  rw [hamp, hpow]
  linear_combination
    (Real.sqrt s*s^k*m^(2*k+1)*((11/6+1/(12*((k:ℝ)+1)))*((27/16:ℝ)*m)-(9/32)*j))*hscale

theorem polar_tetra_kernel (r : ℕ) (hr : 0 < r) (t θ : ℝ)
    (hs : 0 ≤ simplexTriple (polarZ t θ) (polarY t θ)) :
    (3:ℝ)^(9*r)*tetraSimplexKernel r (polarZ t θ) (polarY t θ) =
      (16:ℝ)^(2*r)*(36*(r:ℝ)*Real.sqrt 3)*
        (radialL t (Real.cos (3*θ))^(2*r-1)*radialAmplitude (2*(r:ℝ)) t (Real.cos (3*θ))) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  let s := simplexTriple (polarZ t θ) (polarY t θ)
  let m := simplexTetraFactor (polarZ t θ) (polarY t θ)
  let j := simplexTetraDerivative (polarZ t θ) (polarY t θ)
  let z := Real.cos (3*θ)
  have hP : radialP t z = 27*s := by dsimp [s,z]; rw [polar_triple]; ring
  have hD : radialD t z = (27/16:ℝ)*m := by dsimp [m,z]; rw [polar_tetraFactor]; ring
  have hA := polar_amplitude (2*((k:ℝ)+1)) t θ (by positivity)
  change _ * radialD t z - _ * j = radialAmplitude (2*((k:ℝ)+1)) t z at hA
  rw [tetraSimplexKernel, radialL, hP, hD, Nat.succ_sub_one, show 2*(k.succ)-1 = 2*k+1 by omega]
  push_cast
  rw [← hA, hD]
  have he : (6:ℝ)*(2*((k:ℝ)+1)) = 12*((k:ℝ)+1) := by ring
  rw [he]
  exact scale_kernel k s m j hs

theorem radialAmplitude_le_three {q t z : ℝ} (hq : 1 ≤ q) (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (hz : z ≤ 1) : radialAmplitude q t z ≤ 3 := by
  have h6 : 1/(6*q) ≤ (1:ℝ)/6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h12 : 1/(12*q) ≤ (1:ℝ)/12 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h32 : 1/(32*q) ≤ (1:ℝ)/32 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hq₀ : 0 < q := by linarith
  have h₃ : t^3*z ≤ 1 :=
    (mul_le_mul_of_nonneg_left hz (pow_nonneg ht 3)).trans (by simpa using pow_le_one₀ ht ht₁ (n:=3))
  have h₄ : t^4 ≤ 1 := pow_le_one₀ ht ht₁
  have hu := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 3/4+1/(12*q))
  have hv := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 11/32+1/(32*q))
  unfold radialAmplitude
  linarith [sq_nonneg t]

end TP144.Qu

#print axioms TP144.Qu.polar_tetra_kernel
#print axioms TP144.Qu.radialAmplitude_le_three
