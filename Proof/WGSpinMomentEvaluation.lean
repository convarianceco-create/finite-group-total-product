module

public import Proof.WGSpinTetraMoment
public import Proof.WGSpinMomentFormula

@[expose] public section

/-! Binomial expansion of the tetrahedral amplitude over the rational square moments. -/
namespace TP144.Qu
open Finset MvPolynomial

def complementMoment (value : ℕ → ℕ → ℚ) (a b : ℕ) : ℚ :=
  ∑ j ∈ range (b+1), (-1)^j * (b.choose j : ℚ) * value a j

def tetraMomentSum (value : ℕ → ℕ → ℚ) (r : ℕ) : ℚ :=
  ∑ j ∈ range (2*r), ((2*r-1).choose j : ℚ) * 4^j *
    ((1+22*(r : ℚ)) * value (r+j) (2*(2*r-1-j)+2) -
      8*(r : ℚ) * value (r+j) (2*(2*r-1-j)+1) +
      (4+72*(r : ℚ)) * value (r+j+1) (2*(2*r-1-j)))

def tetraMoment (r : ℕ) : ℚ := tetraMomentSum (complementMoment monomialMoment) r

noncomputable section

@[local simp] private theorem moment_const_mul (c : ℂ) (p : SquarePoly) :
    moment true (C c * p) = c * moment true p := by rw [C_mul', map_smul, smul_eq_mul]

theorem complementMoment_correct (a b : ℕ) :
    (complementMoment monomialMoment a b : ℂ) = moment true (triple^a * (1-pairwise)^b) := by
  rw [complementMoment, show 1-pairwise = -pairwise+1 by ring, add_pow, mul_sum, map_sum]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  have h : triple^a * ((-pairwise)^j * 1^(b-j) * (b.choose j : SquarePoly)) =
      C ((-1:ℂ)^j * (b.choose j : ℂ)) * (triple^a * pairwise^j) := by
    rw [neg_pow, one_pow, mul_one]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [h, moment_const_mul, ← monomialMoment_correct]

private theorem tetraMoment_term (r n j : ℕ) :
    (triple^r * (((1-pairwise)^2)^(n-j) * (4*triple)^j * (n.choose j : SquarePoly))) *
        ((1+22*(r : SquarePoly))*(1-pairwise)^2 - 8*(r : SquarePoly)*(1-pairwise) +
          (4+72*(r : SquarePoly))*triple) =
      C ((n.choose j : ℂ)*4^j) *
        (C (1+22*(r : ℂ)) * (triple^(r+j)*(1-pairwise)^(2*(n-j)+2)) -
          C (8*(r : ℂ)) * (triple^(r+j)*(1-pairwise)^(2*(n-j)+1)) +
          C (4+72*(r : ℂ)) * (triple^(r+j+1)*(1-pairwise)^(2*(n-j)))) := by
  rw [mul_pow (4 : SquarePoly) triple, ← pow_mul, pow_add triple r j,
    pow_add triple (r+j) 1, pow_add (1-pairwise) (2*(n-j)) 2, pow_add (1-pairwise) (2*(n-j)) 1]
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat, map_natCast, pow_one]
  ring

theorem tetraMoment_correct (r : ℕ) (hr : 0 < r) :
    (tetraMoment r : ℂ) = moment true (tetraMomentPolynomial r) := by
  let n := 2*r-1
  have hn : n+1=2*r := by omega
  have hb : (1+22*(r : SquarePoly))*tetraFactor - 2*r*tetraDerivative =
      (1+22*(r : SquarePoly))*(1-pairwise)^2 - 8*r*(1-pairwise) + (4+72*r)*triple := by
    unfold tetraFactor tetraDerivative
    ring
  unfold tetraMoment tetraMomentSum tetraMomentPolynomial
  rw [hb]
  change _ = moment true (triple^r * tetraFactor^n * _)
  rw [tetraFactor, add_comm ((1-pairwise)^2), add_pow, mul_sum, sum_mul, map_sum, hn]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  rw [mul_comm ((4*triple)^j) (((1-pairwise)^2)^(n-j)), tetraMoment_term]
  simp only [map_add, map_sub, moment_const_mul, ← complementMoment_correct]
  simp only [← map_add C, moment_const_mul, ← complementMoment_correct, n]

end
end TP144.Qu

#print axioms TP144.Qu.complementMoment_correct
#print axioms TP144.Qu.tetraMoment_correct
