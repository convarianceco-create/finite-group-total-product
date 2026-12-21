module

public import Proof.Regular
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace TotalProduct.Irrep
noncomputable section
open scoped ComplexConjugate
open Representation
universe u
variable {G : Type u} [Group G] [Fintype G] (X : Irrep G)

/-- An invariant Hermitian form, obtained by orbit-summing the coordinate pairing.
The second argument is linear. -/
def aver (u : X.V) : X.V →ₗ[ℂ] ℂ :=
  ∑ g : G, ∑ j : Fin X.d,
    let f := ((Module.finBasis ℂ X.V).coord j).comp (X.ρ g)
    conj (f u) • f

theorem aver_apply (u v : X.V) :
    X.aver u v = ∑ g : G, ∑ j : Fin X.d,
      conj ((Module.finBasis ℂ X.V).repr (X.ρ g u) j) *
           ((Module.finBasis ℂ X.V).repr (X.ρ g v) j) := by
  simp only [aver, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.comp_apply]
  rfl

theorem aver_symm (u v : X.V) : conj (X.aver u v) = X.aver v u := by
  simp only [aver_apply,map_sum,map_mul,starRingEnd_self_apply]
  exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem aver_invariant (u v : X.V) (g : G) :
    X.aver (X.ρ g u) (X.ρ g v) = X.aver u v := by
  rw [aver_apply,aver_apply]
  apply Fintype.sum_equiv (Equiv.mulRight g)
  intro a
  simp only [show (Equiv.mulRight g) a = a * g by rfl,map_mul,Module.End.mul_apply]

theorem aver_diag (u : X.V) :
    X.aver u u = ↑(∑ g : G, ∑ j : Fin X.d, ‖(Module.finBasis ℂ X.V).repr (X.ρ g u) j‖ ^ 2 : ℝ) := by
  rw [aver_apply]
  simp only [Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [mul_comm,Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem aver_ne (u : X.V) (hu : u ≠ 0) : X.aver u u ≠ 0 := by
  intro h
  rw [aver_diag,Complex.ofReal_eq_zero] at h
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)).mp h 1 (Finset.mem_univ _)
  apply hu
  refine (Module.finBasis ℂ X.V).ext_elem (fun i => ?_)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)).mp h1 i (Finset.mem_univ _)
  simpa using hi

/-- The covector corresponding to u divided by its squared norm in aver. -/
def cov (u : X.V) : X.V →ₗ[ℂ] ℂ := (X.aver u u)⁻¹ • X.aver u

def overlap (u : X.V) (g : G) : ℂ := X.cov u (X.ρ g u)

theorem cov_self (u : X.V) (hu : u ≠ 0) : X.cov u u = 1 := by
  exact inv_mul_cancel₀ (X.aver_ne u hu)

theorem overlap_inv (u : X.V) (g : G) : X.overlap u g⁻¹ = conj (X.overlap u g) := by
  have h := X.aver_invariant u (X.ρ g⁻¹ u) g
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,Module.End.one_apply] at h
  simp only [overlap,cov,LinearMap.smul_apply,smul_eq_mul,map_mul,map_inv₀,aver_symm,h]

/-- Schur averaging on the full endomorphism algebra. -/
theorem average_end (T : Module.End ℂ X.V) :
    (∑ g : G, X.ρ g * T * X.ρ g⁻¹) =
    ((Fintype.card G : ℂ) * LinearMap.trace ℂ X.V T / X.d) • (1 : Module.End ℂ X.V) := by
  let S : X.ρ.IntertwiningMap X.ρ :=
    { toLinearMap := ∑ g : G, X.ρ g * T * X.ρ g⁻¹
      isIntertwining' := by
        intro h
        change (∑ g : G, X.ρ g * T * X.ρ g⁻¹) * X.ρ h =
          X.ρ h * (∑ g : G, X.ρ g * T * X.ρ g⁻¹)
        rw [Finset.sum_mul,Finset.mul_sum]
        symm
        apply Fintype.sum_equiv (Equiv.mulLeft h)
        intro g
        simp only [show (Equiv.mulLeft h) g = h * g by rfl, mul_inv_rev, map_mul, mul_assoc]
        rw [← map_mul,inv_mul_cancel,map_one,mul_one] }
  obtain ⟨z,hz⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := X.ρ)).2 S
  have he : z • (1 : Module.End ℂ X.V) = ∑ g : G, X.ρ g * T * X.ρ g⁻¹ :=
    congrArg IntertwiningMap.toLinearMap hz
  have h := congrArg (LinearMap.trace ℂ X.V) he
  have ht (g : G) : LinearMap.trace ℂ X.V (X.ρ g * T * X.ρ g⁻¹) = LinearMap.trace ℂ X.V T := by
    rw [LinearMap.trace_mul_cycle, ← map_mul, inv_mul_cancel,map_one,one_mul]
  simp only [map_smul,LinearMap.trace_one,smul_eq_mul,map_sum,ht,
     Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  rw [← he]
  exact congrArg (fun a : ℂ => a • (1 : Module.End ℂ X.V))
    ((eq_div_iff (Nat.cast_ne_zero.mpr X.d_pos.ne')).mpr h)

/-- Schur orthogonality in the invariant metric, with no unitary
realization or choice of a normalized basis in the hypotheses. -/
theorem sum_norm_overlap_sq (u : X.V) (hu : u ≠ 0) :
    (∑ g : G, ‖X.overlap u g‖^2) = (Fintype.card G : ℝ) / X.d := by
  have h := congrArg (fun f : Module.End ℂ X.V => X.cov u (f u))
    (X.average_end ((X.cov u).smulRight u))
  simp only [LinearMap.sum_apply,map_sum, Module.End.mul_apply,
    LinearMap.smulRight_apply,map_smul,smul_eq_mul,LinearMap.trace_smulRight,
    LinearMap.smul_apply,Module.End.one_apply,X.cov_self u hu,mul_one] at h
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_natCast]
  rw [← h]
  apply Finset.sum_congr rfl
  intro g _
  change _ = X.overlap u g⁻¹ * X.overlap u g
  rw [overlap_inv,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

omit [Group G] [Fintype G] in
/-- A logarithmic AM–GM estimate without any division by an overlap.
This form accepts zero inputs. -/
theorem exp_prod (b : G → ℝ) (S : Finset G) (h : ∀ g, 0 ≤ b g) (L : ℝ) (hL : 0 ≤ L) :
    L ^ S.card * (∏ g ∈ S, b g) ≤ Real.exp (L * ∑ g ∈ S, b g - S.card) := by
  have hsum : ∑ g ∈ S, (L * b g - 1) = L * (∑ g ∈ S, b g) - S.card := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [← hsum, Real.exp_sum, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg hL (h i)) ?_
  intro g _
  simpa using Real.add_one_le_exp (L * b g - 1)

theorem sum_sq_subset (u : X.V) (hu : u ≠ 0) (S : Finset G) :
    (∑ g ∈ S, ‖X.overlap u g‖^2) ≤ (Fintype.card G : ℝ) / X.d := by
  rw [← X.sum_norm_overlap_sq u hu]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

/-- Squared form of the sharp AM–GM estimate after arbitrary deletions. -/
theorem deleted_product_sq (u : X.V) (hu : u ≠ 0) (S : Finset G) :
    (∏ g ∈ S, ‖X.overlap u g‖)^2 ≤
       ((Fintype.card G : ℝ) / (X.d * S.card)) ^ S.card := by
  by_cases hs : S.card = 0
  · rw [Finset.card_eq_zero.mp hs]
    simp
  have hS : (0:ℝ) < S.card := by exact_mod_cast (Nat.pos_of_ne_zero hs)
  have hd : (0:ℝ) < X.d := by exact_mod_cast X.d_pos
  let L := (X.d : ℝ) * S.card / Fintype.card G
  have hL : 0 < L := by unfold L; positivity
  have he := exp_prod (fun g => ‖X.overlap u g‖^2) S (fun _ => sq_nonneg _) L hL.le
  have hsum := mul_le_mul_of_nonneg_left (X.sum_sq_subset u hu S) hL.le
  have hzero : L * ((Fintype.card G : ℝ) / X.d) = S.card := by
    dsimp [L]
    field_simp
  rw [hzero] at hsum
  rw [Finset.prod_pow] at he
  have h1 := he.trans ((Real.exp_le_exp.mpr (sub_nonpos.mpr hsum)).trans_eq Real.exp_zero)
  rw [show ((Fintype.card G : ℝ) / (X.d * S.card)) = L⁻¹ by unfold L; rw [inv_div],inv_pow]
  rw [← one_div,le_div_iff₀ (by positivity),mul_comm]
  exact h1

/-- The squared second bound of Section 2, valid even when all letters
are removed. This avoids negative or fractional powers. -/
theorem deleted_product_exp [DecidableEq G] (u : X.V) (hu : u ≠ 0) (J : Finset G) :
    (X.d : ℝ) ^ Fintype.card G * (∏ g ∈ Jᶜ, ‖X.overlap u g‖)^2 ≤
      (Real.exp 1 * X.d)^J.card := by
  have hd : (0:ℝ) < X.d := by exact_mod_cast X.d_pos
  have he := exp_prod (fun g => ‖X.overlap u g‖^2) Jᶜ (fun _ => sq_nonneg _) X.d hd.le
  have hsum := mul_le_mul_of_nonneg_left (X.sum_sq_subset u hu Jᶜ) hd.le
  rw [mul_div_cancel₀ _ hd.ne'] at hsum
  have hcomp : Jᶜ.card + J.card = Fintype.card G := by
    rw [Finset.card_compl,Nat.sub_add_cancel (Finset.card_le_univ J)]
  have hco : (Jᶜ.card : ℝ) + J.card = Fintype.card G := by exact_mod_cast hcomp
  have hh : (X.d : ℝ) * (∑ g ∈ Jᶜ, ‖X.overlap u g‖^2) - Jᶜ.card ≤ J.card := by linarith
  rw [Finset.prod_pow] at he
  have hb := he.trans (Real.exp_le_exp.mpr hh)
  rw [← hcomp,pow_add,mul_pow,← Real.exp_nat_mul,mul_one]
  calc
    _ = ((X.d : ℝ)^Jᶜ.card * (∏ g ∈ Jᶜ, ‖X.overlap u g‖)^2) * X.d^J.card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (by positivity)


/-- The first product estimate of Section 2, in the manuscript's real exponents. -/
theorem deleted_product [DecidableEq G] (u : X.V) (hu : u ≠ 0) (J : Finset G) :
    ∏ g ∈ Jᶜ, ‖X.overlap u g‖ ≤
    ((Fintype.card G : ℝ) / (X.d * ((Fintype.card G : ℝ) - J.card))) ^
      (((Fintype.card G : ℝ) - J.card)/2) := by
  rw [← Nat.cast_sub (Finset.card_le_univ J),← Finset.card_compl]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num),
      Real.rpow_natCast]
  exact X.deleted_product_sq u hu Jᶜ

/-- Exponential form used for the regularized sum over minors. -/
theorem deleted_exp [DecidableEq G] (u : X.V) (hu : u ≠ 0) (J : Finset G) :
    ∏ g ∈ Jᶜ, ‖X.overlap u g‖ ≤
    (X.d : ℝ) ^ (-(Fintype.card G : ℝ) / 2) *
      (Real.exp 1 * X.d) ^ ((J.card : ℝ) / 2) := by
  have hd : (0:ℝ) < X.d := by exact_mod_cast X.d_pos
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  rw [mul_pow,← Real.rpow_mul_natCast hd.le,← Real.rpow_mul_natCast (by positivity),
      Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num),div_mul_cancel₀ _ (by norm_num),
      Real.rpow_neg hd.le, Real.rpow_natCast,Real.rpow_natCast,le_inv_mul_iff₀ (by positivity)]
  exact X.deleted_product_exp u hu J

/-- In a set of scalar-acting letters, every normalized overlap has modulus one. -/
theorem scalar_overlap (u : X.V) (hu : u ≠ 0) {g : G}
    (hg : ∃ z : ℂ, X.ρ g = z • (1 : Module.End ℂ X.V)) :
    ‖X.overlap u g‖ = 1 := by
  obtain ⟨z,hz⟩ := hg
  have hroot : z ^ Fintype.card G = 1 := by
    have he : (X.ρ g)^Fintype.card G = 1 := by rw [← map_pow,pow_card_eq_one,map_one]
    rw [hz,smul_pow,one_pow] at he
    apply smul_left_injective ℂ hu
    have hc := congrArg (fun f : Module.End ℂ X.V => f u) he
    simpa using hc
  simp only [overlap,hz,LinearMap.smul_apply, Module.End.one_apply,map_smul, smul_eq_mul,
    X.cov_self u hu,mul_one]
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg z) (Fintype.card_pos (α:=G)).ne').mp
  rw [← norm_pow,hroot,norm_one]

/-- Exact square mass used in Appendix C after discarding f scalar matrices. -/
theorem remove_scalar [DecidableEq G] (u : X.V) (hu : u ≠ 0) (F : Finset G)
    (hf : ∀ g ∈ F, ∃ z : ℂ, X.ρ g = z • (1 : Module.End ℂ X.V)) :
    ∑ g ∈ Fᶜ, ‖X.overlap u g‖^2 = (Fintype.card G:ℝ) / X.d - F.card := by
  have h := F.sum_add_sum_compl (fun g => ‖X.overlap u g‖^2)
  have he : ∑ g ∈ F, ‖X.overlap u g‖^2 = F.card := by
    calc
      _ = ∑ _g ∈ F, (1:ℝ) := Finset.sum_congr rfl fun g hg => by rw [X.scalar_overlap u hu (hf g hg),one_pow]
      _ = _ := by simp
  rw [he, X.sum_norm_overlap_sq u hu] at h
  linarith

end
end TotalProduct.Irrep
