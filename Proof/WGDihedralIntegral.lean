module

public import Proof.WGDihedralBias
public import Proof.WGThreeAverage
public import Proof.Upper

@[expose] public section

/-! The real radial integral for a dihedral projective quotient. -/
noncomputable section
open Finset MeasureTheory Set
open scoped Interval
namespace TotalProduct.Dihedral

def radialVariable (u : ℝ) : ℝ := u * (1-u)

def diagonalValue (m : ℕ) (u : ℝ) : ℝ := u^m - (-(1-u))^m

def radialMass (m r : ℕ) : ℝ :=
  ∫ u in (0:ℝ)..1, radialVariable u^(m*r-1) * diagonalValue m u^(2*r)

def radialLoad (m r : ℕ) : ℝ :=
  scale (4*(m*r)) * (((2*r).choose r : ℝ) * (m*r) / 2) * radialMass m r

theorem beta_nat_real (a b : ℕ) :
    (∫ u in (0:ℝ)..1, u^a*(1-u)^b) =
      (a.factorial : ℝ) * b.factorial / (a+b+1).factorial := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  push_cast
  exact ThreeAverage.beta_nat a b

private theorem radial_expansion (m r : ℕ) (hp : 0 < m*r) (u : ℝ) :
    radialVariable u^(m*r-1) * diagonalValue m u^(2*r) =
      ∑ j ∈ range (2*r+1), (blockCoefficient m (2*r) j : ℝ) *
        (u^(m*r+m*j-1) * (1-u)^(m*r+m*(2*r-j)-1)) := by
  have h : diagonalValue m u = u^m + (rootSign m : ℝ) * (1-u)^m := by
    unfold diagonalValue rootSign
    push_cast
    rw [show -(1-u) = (-1)*(1-u) by ring, mul_pow]
    ring
  rw [h, add_pow, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h₁ : m*r+m*j-1 = (m*r-1)+m*j := by omega
  have h₂ : m*r+m*(2*r-j)-1 = (m*r-1)+m*(2*r-j) := by omega
  rw [h₁,h₂,pow_add,pow_add]
  simp only [radialVariable, blockCoefficient, Int.cast_mul, Int.cast_pow, Int.cast_natCast, mul_pow, pow_mul]
  ring

theorem radialMass_eq (m r : ℕ) (hp : 0 < m*r) :
    radialMass m r = (radialNumerator m r : ℝ) / (4*(m*r)-1).factorial := by
  unfold radialMass radialNumerator
  simp_rw [radial_expansion m r hp, intervalIntegral.integral_finsetSum (f := fun (j : ℕ) (u : ℝ) =>
    (blockCoefficient m (2*r) j : ℝ) * (u^(m*r+m*j-1) * (1-u)^(m*r+m*(2*r-j)-1)))
    (fun j _ => (by fun_prop : Continuous fun u : ℝ => (blockCoefficient m (2*r) j : ℝ) *
      (u^(m*r+m*j-1) * (1-u)^(m*r+m*(2*r-j)-1))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, beta_nat_real, Int.cast_sum, sum_div]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ 2*r := by have := mem_range.mp hj; omega
  have hn : (m*r+m*j-1)+(m*r+m*(2*r-j)-1)+1 = 4*(m*r)-1 := by
    have hs : m*j + m*(2*r-j) = 2*(m*r) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' hj']
      ring
    omega
  rw [hn]
  push_cast
  ring

theorem radialVariable_bounds {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 ≤ radialVariable u ∧ radialVariable u ≤ 1/4 := by
  obtain ⟨ha,hb⟩ := hu
  exact ⟨mul_nonneg ha (sub_nonneg.mpr hb), by dsimp [radialVariable]; nlinarith [sq_nonneg (u-1/2)]⟩

theorem radialMass_nonneg (m r : ℕ) : 0 ≤ radialMass m r := by
  unfold radialMass
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro u hu
  rw [pow_mul]
  exact mul_nonneg (pow_nonneg (radialVariable_bounds hu).1 _) (pow_nonneg (sq_nonneg _) _)

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem load_eq_radial_of_projective_dihedral (X : Irrep G) (hd : X.d = 2)
    {m : ℕ} [NeZero m] (hm : 3 ≤ m) (h : Nonempty ((G ⧸ X.scalarSubgroup) ≃* DihedralGroup m)) :
    load X = 0 ∨ ∃ r : ℕ, 0 < r ∧ Fintype.card G = 4*(m*r) ∧ load X = radialLoad m r := by
  rcases projective_dihedral_bias X hd hm h with hz | ⟨r,hr,hn,hbias⟩
  · exact Or.inl (by simp [load, hz])
  · right
    refine ⟨r,hr,hn,?_⟩
    have hp : 0 < m*r := Nat.mul_pos (by omega) hr
    have he := radialMass_eq m r hp
    have hN : 0 ≤ (radialNumerator m r : ℝ) := by
      have hpos : (0:ℝ) < ((4*(m*r)-1).factorial : ℝ) := by positivity
      have hratio := he ▸ radialMass_nonneg m r
      have hmul := mul_nonneg hratio hpos.le
      rwa [div_mul_cancel₀ _ hpos.ne'] at hmul
    rw [load, hn, hbias, abs_of_nonneg hN, radialLoad, he]
    ring

end TotalProduct.Dihedral

#print axioms TotalProduct.Dihedral.radialMass_eq
#print axioms TotalProduct.Dihedral.load_eq_radial_of_projective_dihedral

