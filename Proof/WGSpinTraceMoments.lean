module

public import Proof.WGSpinMoments
public import Proof.WGSpinQuaternionBias
public import Proof.WGKleinTrace

@[expose] public section

/-! The factorial pairing with the two-dimensional trace reduces to three square moments. -/
noncomputable section
namespace TP144.Qu
open MvPolynomial Finset Polar

set_option maxRecDepth 4096

private theorem pure_trace_even (d : ℕ) : (TotalProduct.Klein.pure ^ (2*d)).trace =
    2 * (-expand 2 sumCoordinates)^d := by
  let P := TotalProduct.Klein.pure
  have ht : P.trace = 0 := by simp [P, TotalProduct.Klein.pure, Matrix.trace_fin_two, neg_mul]
  have hd : P.det = expand 2 sumCoordinates := by
    have hi : (C Complex.I : SquarePoly)^2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
    rw [Matrix.det_fin_two]
    simp only [P, TotalProduct.Klein.pure, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.of_apply, sumCoordinates, Fin.sum_univ_three, map_add, expand_X]
    linear_combination -(X (0 : Fin 3)^2 + X (2 : Fin 3)^2) * hi
  have hsq : P^2 = (-expand 2 sumCoordinates) • (1 : Matrix (Fin 2) (Fin 2) SquarePoly) := by
    rw [Polar.matrix_sq, ht, hd, zero_smul, zero_sub, neg_smul]
  change (P^(2*d)).trace = _
  rw [pow_mul, hsq, smul_pow, one_pow, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  exact mul_comm _ _

private theorem trace_scalar_coeff (n k : ℕ) (hk : k ≤ n) :
    (Polynomial.coeff (finSuccEquiv ℂ 3 (Four.scaledTrace n)) k) =
      (n.choose k : SquarePoly) * (TotalProduct.Klein.pure ^ (n-k)).trace := by
  let R := rename (R := ℂ) (@Fin.succ 3)
  let W : Mat := (X (0 : Fin 4) : Forms) • 1
  let V : Mat := R.toRingHom.mapMatrix TotalProduct.Klein.pure
  let E := finSuccEquiv ℂ 3
  have hWV : W + V = (2 : Forms) • B := by
    have h2 : (2 : Forms) * C ((2 : ℂ)⁻¹) = 1 := by
      rw [← map_ofNat C 2, ← map_mul]
      norm_num
    rw [B, smul_smul, h2, one_smul]
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [W, V, R, TotalProduct.Klein.pure, Matrix.add_apply, Matrix.smul_apply, sub_eq_add_neg]
  have ht : ((W+V)^n).trace = Four.scaledTrace n := by
    rw [hWV, smul_pow, Matrix.trace_smul, trace_lucas, Four.scaledTrace, smul_eq_mul]
  have hc : Commute W V := by
    show W * V = V * W
    simp [W]
  have hpow (i : ℕ) : (W^i * V^(n-i) * (n.choose i : ℕ)).trace =
      (n.choose i : Forms) * (X (0 : Fin 4)^i * R (TotalProduct.Klein.pure^(n-i)).trace) := by
    have hW : W^i = (X (0 : Fin 4)^i : Forms) • (1 : Mat) := by
      rw [show W = (X (0 : Fin 4) : Forms) • (1 : Mat) from rfl, smul_pow, one_pow]
    have hV : (V^(n-i)).trace = R (TotalProduct.Klein.pure^(n-i)).trace := by
      change ((R.toRingHom.mapMatrix TotalProduct.Klein.pure)^(n-i)).trace = _
      rw [← map_pow]
      simp [Matrix.trace, Matrix.diag]
    rw [hW, smul_mul_assoc, one_mul, ← nsmul_eq_mul']
    have hnat (j : ℕ) (D : Mat) : (j • D).trace = j • D.trace :=
      map_nsmul (Matrix.traceAddMonoidHom (Fin 2) Forms) j D
    rw [hnat, Matrix.trace_smul, hV]
    simp [smul_eq_mul, nsmul_eq_mul]
  have hR (f : SquarePoly) : E (R f) = Polynomial.C f := by
    induction f using MvPolynomial.induction_on with
    | C c => simp [E, R, finSuccEquiv_apply]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, hp, R, rename_X, E, finSuccEquiv_X_succ]
  have hterm (i : ℕ) :
      (E ((W^i * V^(n-i) * (n.choose i : ℕ)).trace)).coeff k =
        if k = i then (n.choose i : SquarePoly) * (TotalProduct.Klein.pure^(n-i)).trace else 0 := by
    rw [hpow, map_mul, map_mul, map_pow, hR]
    simp only [E, finSuccEquiv_X_zero, map_natCast]
    rw [← map_natCast Polynomial.C]
    rw [show Polynomial.C (n.choose i : SquarePoly) *
          (Polynomial.X^i * Polynomial.C (TotalProduct.Klein.pure^(n-i)).trace) =
        Polynomial.C ((n.choose i : SquarePoly) * (TotalProduct.Klein.pure^(n-i)).trace) *
          Polynomial.X^i by rw [map_mul]; ring, Polynomial.coeff_C_mul_X_pow]
  change (E (Four.scaledTrace n)).coeff k = _
  rw [← ht, hc.add_pow, Matrix.trace_sum, map_sum, Polynomial.finsetSum_coeff]
  simp_rw [hterm]
  rw [sum_eq_single_of_mem k (mem_range.mpr (by omega))]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]

private theorem scaledTrace_coeff_even (a : ℕ) (m : Fin 3 →₀ ℕ) :
    (Four.scaledTrace (2*(a+m.degree))).coeff ((2 • m).cons (2*a)) =
      2 * (-1)^m.degree * ((2*(a+m.degree)).choose (2*a) : ℂ) * (m.multinomial : ℂ) := by
  rw [← finSuccEquiv_coeff_coeff, trace_scalar_coeff _ _ (by omega),
    show 2*(a+m.degree)-2*a = 2*m.degree by omega, pure_trace_even,
    neg_pow, ← map_ofNat C 2, ← map_natCast C,
    show (-1 : SquarePoly)^m.degree = C ((-1 : ℂ)^m.degree) by rw [map_pow, map_neg, map_one]]
  simp only [coeff_C_mul]
  rw [← map_pow (expand 2), coeff_expand_smul 2 (by decide), sumCoordinates, coeff_sum_X_pow_of_fintype]
  rw [ite_eq_left (show m.sum (fun _ j => j) = m.degree from rfl)]
  ring

theorem weighted_scaledTrace_coeff_even (a : ℕ) (m : Fin 3 →₀ ℕ) :
    fact ((2 • m).cons (2*a)) * (Four.scaledTrace (2*(a+m.degree))).coeff ((2 • m).cons (2*a)) =
      (2 * ((2*(a+m.degree)).factorial : ℂ)) *
        ((2*(m.degree : ℂ)+1) * (-1)^m.degree * (momentWeight m / (oddProduct (m.degree+1) : ℂ))) := by
  let d := m.degree
  have hchoose : (((2*(a+d)).choose (2*a) : ℕ) : ℂ) * ((2*a).factorial : ℂ) *
      ((2*d).factorial : ℂ) = ((2*(a+d)).factorial : ℂ) := by
    exact_mod_cast (show (2*(a+d)).choose (2*a) * (2*a).factorial * (2*d).factorial = _ by
      rw [← show 2*(a+d)-2*a = 2*d by omega]
      exact Nat.choose_mul_factorial_mul_factorial (by omega))
  have hm : (∏ i : Fin 3, ((m i).factorial : ℂ)) * (m.multinomial : ℂ) = (d.factorial : ℂ) := by
    have he : m.multinomial = Nat.multinomial univ m := m.multinomial_eq_of_support_subset (subset_univ _)
    rw [he, show d = ∑ i, m i from Finsupp.degree_eq_sum m]
    exact_mod_cast (Nat.multinomial_spec univ m)
  have hf : (∏ i : Fin 3, ((2 * m i).factorial : ℂ)) =
      (2:ℂ)^d * (∏ i, ((m i).factorial : ℂ)) * momentWeight m := by
    simp only [factorial_even, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Finset.prod_mul_distrib,
      momentWeight, Finset.prod_pow_eq_pow_sum, show ∑ i, m i = d from (Finsupp.degree_eq_sum m).symm]
  have hf' : (∏ i : Fin 3, ((2 * m i).factorial : ℂ)) * (m.multinomial : ℂ) =
      ((2*d).factorial : ℂ) * (momentWeight m / (oddProduct d : ℂ)) := by
    rw [hf, mul_right_comm _ _ (m.multinomial : ℂ), mul_assoc ((2:ℂ)^d), hm, factorial_even]
    push_cast
    have h : (oddProduct d : ℂ) ≠ 0 := by exact_mod_cast (oddProduct_pos d).ne'
    field_simp [h]
  have hweight : (2*(d : ℂ)+1) * (momentWeight m / (oddProduct (d+1) : ℂ)) =
      momentWeight m / (oddProduct d : ℂ) := by
    rw [oddProduct_succ]
    push_cast
    have h : (2*(d : ℂ)+1) ≠ 0 := by exact_mod_cast (show 2*d+1 ≠ 0 by omega)
    rw [← mul_div_assoc, mul_div_mul_left _ _ h]
  rw [scaledTrace_coeff_even, fact, Fin.prod_univ_succ]
  simp only [Finsupp.cons_zero, Finsupp.cons_succ, Finsupp.smul_apply, nsmul_eq_mul]
  change ((2*a).factorial : ℂ) * (∏ i : Fin 3, ((2*m i).factorial : ℂ)) * _ = _
  calc
    _ = 2 * (-1)^d * ((((2*(a+d)).choose (2*a) : ℕ) : ℂ) * ((2*a).factorial : ℂ)) *
        ((∏ i : Fin 3, ((2*m i).factorial : ℂ)) * (m.multinomial : ℂ)) := by ring
    _ = 2 * (-1)^d * ((2*(a+d)).factorial : ℂ) * (momentWeight m / (oddProduct d : ℂ)) := by
      rw [hf']
      linear_combination (2 * (-1)^d * (momentWeight m / (oddProduct d : ℂ))) * hchoose
    _ = _ := by rw [← hweight]; ring

end TP144.Qu

#print axioms TP144.Qu.weighted_scaledTrace_coeff_even
