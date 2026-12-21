module

public import Proof.WGSpinTraceMoments

@[expose] public section

/-! The quaternion trace pairing acts on the squares of three direction coordinates. -/
noncomputable section
namespace TP144.Qu
open MvPolynomial Finset Polar

def squareDirection : Forms →ₐ[ℂ] SquarePoly := bind₁ (Fin.cases 1 fun j => -X j)

@[simp] theorem squareDirection_X_zero : squareDirection (X 0) = 1 := by
  simp [squareDirection]

@[simp] theorem squareDirection_X_succ (i : Fin 3) : squareDirection (X i.succ) = -X i := by
  simp [squareDirection]

private theorem squareDirection_monomial (a : ℕ) (m : Fin 3 →₀ ℕ) (c : ℂ) :
    squareDirection (monomial (m.cons a) c) = monomial m (c * (-1)^m.degree) := by
  rw [squareDirection, bind₁_monomial]
  let L : Fin 4 → SquarePoly := Fin.cases 1 fun j => -X j
  change C c * (m.cons a).prod (fun i k => L i ^ k) = _
  have hprod := Finsupp.prod_fintype (m.cons a) (fun i k => L i ^ k) (fun _ => pow_zero _)
  rw [hprod, Fin.prod_univ_succ]
  simp only [L, Fin.cases_zero, Finsupp.cons_zero, one_pow, Fin.cases_succ, Finsupp.cons_succ, one_mul]
  simp_rw [show ∀ i : Fin 3, (-X i : SquarePoly)^m i = (-1)^m i * X i^m i by intro i; rw [neg_pow]]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, monomial_eq]
  have hprod' := Finsupp.prod_of_support_subset m (subset_univ _)
    (fun (i : Fin 3) (k : ℕ) => (X i : SquarePoly)^k) (fun _ _ => pow_zero _)
  change _ = ∏ i : Fin 3, (X i : SquarePoly)^m i at hprod'
  rw [hprod', map_mul, map_pow, map_neg, map_one, mul_assoc]

/-- The factor `2*d + 1 - 2*a` on a monomial whose scalar coordinate has exponent `a`. -/
def traceAmplitude (d : ℕ) : Forms →ₗ[ℂ] Forms :=
  (2*(d : ℂ)+1) • LinearMap.id - (2 : ℂ) •
    ((LinearMap.mulLeft ℂ (X 0)).comp (pderiv (R:=ℂ) (0 : Fin 4)).toLinearMap)

theorem traceAmplitude_apply (d : ℕ) (p : Forms) :
    traceAmplitude d p = C (2*(d : ℂ)+1) * p - C 2 * (X 0 * pderiv 0 p) := by
  rw [C_mul', C_mul']
  rfl

private theorem scaledTrace_square_monomial (a : ℕ) (m : Fin 3 →₀ ℕ) (c : ℂ) :
    pair (Four.scaledTrace (2*(a+m.degree))) (expand 2 (monomial (m.cons a) c)) =
      (2 * ((2*(a+m.degree)).factorial : ℂ)) *
        moment true (squareDirection (traceAmplitude (a+m.degree) (monomial (m.cons a) c))) := by
  have he : (2 : ℕ) • m.cons a = (2 • m).cons (2*a) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  have ha : traceAmplitude (a+m.degree) (monomial (m.cons a) c) =
      monomial (m.cons a) ((2*(m.degree : ℂ)+1)*c) := by
    rw [traceAmplitude_apply, X_mul_pderiv_monomial, Finsupp.cons_zero, smul_monomial,
      C_mul_monomial, C_mul_monomial, ← map_sub]
    congr 1
    simp only [nsmul_eq_mul, Nat.cast_add]
    ring
  rw [expand_monomial, he, pair_monomial, weighted_scaledTrace_coeff_even,
    ha, squareDirection_monomial, moment_monomial, ite_eq_left rfl]
  ring

theorem scaledTrace_pair_square_moment {d : ℕ} (p : Forms) (hp : p.IsHomogeneous d) :
    pair (Four.scaledTrace (2*d)) (expand 2 p) =
      (2 * ((2*d).factorial : ℂ)) * moment true (squareDirection (traceAmplitude d p)) := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, Polar.pair_comm, pair_sum, map_sum, map_sum, map_sum, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [Polar.pair_comm]
  have hdeg : m 0 + m.tail.degree = d := by
    have hd : m.degree = d := (hp.degree_eq_sum_deg_support hm).symm
    rw [← hd, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succ]
    rfl
  simpa only [hdeg, Finsupp.cons_tail] using scaledTrace_square_monomial (m 0) m.tail (p.coeff m)

end TP144.Qu

#print axioms TP144.Qu.scaledTrace_pair_square_moment
