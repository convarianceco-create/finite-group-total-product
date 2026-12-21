module

public import Proof.SparseProof

@[expose] public section

/-! Kernel proof of the implication from a finite, executable integer equality.
This file does not import the compiler-trusted evaluation. -/
open Four FiniteChecks
namespace TP144
set_option maxHeartbeats 1200000

def SpinIntegerCheck : Prop :=
    answer 12 * (d144 : ℤ) * 3^54 =
      (2:ℤ)^144 * (2 * a144) * (2 * Nat.factorial 144)

theorem spin_of_check (h : SpinIntegerCheck) : Eval2 := by
  unfold SpinIntegerCheck at h
  have he := congrArg (fun z : ℤ => (z:ℂ)) h
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat] at he
  have hd : (d144:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr row144.1.ne'
  rw [Four.answer_eq] at he
  rw [Qu.eval2_iff, val2]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_ofNat, Complex.ofReal_pow]
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hd (pow_ne_zero _ (by norm_num)))]
  apply mul_left_cancel₀ (show (2:ℂ)^144 ≠ 0 from pow_ne_zero _ (by norm_num))
  simpa only [mul_assoc] using he

end TP144
#print axioms TP144.spin_of_check
