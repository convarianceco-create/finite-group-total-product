module

public import Proof.WGThreeDirections
public import Proof.WGThreeTraceAverage
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section

/-! Appendix C's finite bound for the actual three-dimensional bias. -/

noncomputable section
open Finset MvPolynomial
open scoped ComplexConjugate

namespace TotalProduct.Irrep

open Fock.Three ThreeAverage

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (X : Irrep G)

omit [DecidableEq G] in
private theorem aver_coords (b : Module.Basis (Fin 3) ℂ X.V) (u : Fin 3 → ℂ) (v : X.V) :
    X.aver (b.equivFun.symm u) v = ∑ i, conj (u i) * X.aver (b i) v := by
  rw [← X.aver_symm]
  have he : b.equivFun.symm u = ∑ i, u i • b i := b.equivFun_symm_apply u
  rw [he, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, map_mul, X.aver_symm]

omit [DecidableEq G] in
private theorem unit_coords (b : Module.Basis (Fin 3) ℂ X.V)
    (hb : ∀ i j, X.aver (b i) (b j) = if i = j then 1 else 0) (u : Fin 3 → ℂ)
    (hu : (∑ i, ‖u i‖^2) = 1) : X.aver (b.equivFun.symm u) (b.equivFun.symm u) = 1 := by
  rw [X.aver_coords]
  simp only [X.aver_eq_basis_coord b hb, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply,
    mul_comm (conj (_ : ℂ)),
    Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum, hu, Complex.ofReal_one]

omit [DecidableEq G] in
private theorem directional_coords (b : Module.Basis (Fin 3) ℂ X.V)
    (hb : ∀ i j, X.aver (b i) (b j) = if i = j then 1 else 0) (u : Fin 3 → ℂ)
    (hu : (∑ i, ‖u i‖^2) = 1) :
    X.directional (b.equivFun.symm u) = quadratic (groupPencil X.ρ b) u := by
  rw [quadratic_eq, ← X.pencil_eq_groupPencil b hb, directional]
  simp only [pencil, smul_sum, Finset.sum_comm (s := (univ : Finset (Fin 3))) (t := (univ : Finset G))]
  apply sum_congr rfl
  intro g _
  have he : X.overlap (b.equivFun.symm u) g = ∑ i, ∑ j, (conj (u i) * u j) * X.entry b (i,j) g := by
    simp only [overlap, cov, X.unit_coords b hb u hu, inv_one, one_smul, X.aver_coords]
    refine sum_congr rfl fun i _ => ?_
    rw [b.equivFun_symm_apply u, map_sum, map_sum, mul_sum]
    simp only [map_smul, smul_eq_mul, mul_assoc, entry]
  simp only [he, map_sum, Finset.sum_mul, map_mul, smul_eq_C_mul, mul_assoc]

def threeMinorC1 (m : ℕ) : ℝ := (2 / 3) * (m : ℝ) / (m + 2 : ℝ)
def threeMinorC2 (m : ℕ) : ℝ := (1 / 3) * (m : ℝ) * (m - 1 : ℝ) / ((m + 2 : ℝ) * (m + 1 : ℝ))

local notation "c1" => threeMinorC1
local notation "c2" => threeMinorC2

private theorem weights (k : ℕ) :
    (((k+4).choose 2 : ℂ) * (c1 (k+2) : ℂ) = (2/3) * ((k+3).choose 2 : ℂ)) ∧
    (((k+4).choose 2 : ℂ) * (c2 (k+2) : ℂ) = (1/3) * ((k+2).choose 2 : ℂ)) := by
  have h₁ : ((k+4).choose 2 : ℝ) * c1 (k+2) = (2/3) * ((k+3).choose 2 : ℝ) := by
    simp only [threeMinorC1, Nat.cast_choose_two, Nat.cast_add, Nat.cast_ofNat]
    field_simp (disch := positivity)
    ring
  have h₂ : ((k+4).choose 2 : ℝ) * c2 (k+2) = (1/3) * ((k+2).choose 2 : ℝ) := by
    simp only [threeMinorC2, Nat.cast_choose_two, Nat.cast_add, Nat.cast_ofNat]
    field_simp (disch := positivity)
    ring
  constructor
  · simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat]
      using congrArg Complex.ofReal h₁
  · simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_one,
      Complex.ofReal_ofNat] using congrArg Complex.ofReal h₂

omit [Group G] [Fintype G] [DecidableEq G] in
private theorem trace_combined_average {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (B : Matrix (Fin 3) (Fin 3) (MvPolynomial G ℂ)) (e : G →₀ ℕ) (k : ℕ) (hN : k+2 < N) :
    ((k+4).choose 2 : ℂ) * avg N ζ (fun u =>
      ((quadratic B u ^ 2 - C (c1 (k+2) : ℂ) * quadratic B u * B.trace
        + C (c2 (k+2) : ℂ) * Polar.Three.sec B) * quadratic B u ^ k).coeff e) =
      (B^(k+2)).trace.coeff e / 3 := by
  let φ₀ := lcoeff ℂ e
  let φ₁ : MvPolynomial G ℂ →ₗ[ℂ] ℂ := (lcoeff ℂ e).comp (LinearMap.mulLeft ℂ B.trace)
  let φ₂ : MvPolynomial G ℂ →ₗ[ℂ] ℂ := (lcoeff ℂ e).comp (LinearMap.mulLeft ℂ (Polar.Three.sec B))
  let q (n : ℕ) := fun u => quadratic B u ^ n
  have he (u : Fin 3 → ℂ) :
      ((quadratic B u ^ 2 - C (c1 (k+2) : ℂ) * quadratic B u * B.trace
        + C (c2 (k+2) : ℂ) * Polar.Three.sec B) * quadratic B u ^ k).coeff e =
      φ₀ (q (k+2) u) + (-(c1 (k+2) : ℂ) * φ₁ (q (k+1) u) + (c2 (k+2) : ℂ) * φ₂ (q k u)) := by
    let a := quadratic B u
    change ((a^2 - C (c1 (k+2) : ℂ) * a * B.trace + C (c2 (k+2) : ℂ) * Polar.Three.sec B) * a^k).coeff e = _
    have h : (a^2 - C (c1 (k+2) : ℂ) * a * B.trace + C (c2 (k+2) : ℂ) * Polar.Three.sec B) * a^k =
        a^(k+2) + (C (-(c1 (k+2) : ℂ)) * (B.trace * a^(k+1)) +
        C (c2 (k+2) : ℂ) * (Polar.Three.sec B * a^k)) := by simp only [pow_add, pow_one, map_neg]; ring
    rw [h]
    change φ₀ (_ + (_ + _)) = _
    rw [map_add, map_add]
    change _ + (((C (-(c1 (k+2) : ℂ)) * (B.trace * a^(k+1))).coeff e) +
      ((C (c2 (k+2) : ℂ) * (Polar.Three.sec B * a^k)).coeff e)) = _
    rw [coeff_C_mul, coeff_C_mul]
    rfl
  have hcont (φ : MvPolynomial G ℂ →ₗ[ℂ] ℂ) (n : ℕ) : Continuous (φ ∘ q n) :=
    continuous_quadratic_pow _ _ _
  have h₀ := avg_quadratic_pow hζ B φ₀ (k+2) hN
  have h₁ := avg_quadratic_pow hζ B φ₁ (k+1) (by omega)
  have h₂ := avg_quadratic_pow hζ B φ₂ k (by omega)
  simp_rw [he]
  rw [avg_add N ζ (f := fun u => φ₀ (q (k+2) u))
      (g := fun u => -(c1 (k+2) : ℂ) * φ₁ (q (k+1) u) + (c2 (k+2) : ℂ) * φ₂ (q k u))
      (hcont φ₀ _) (((hcont φ₁ _).const_mul _).add ((hcont φ₂ _).const_mul _)),
    avg_add N ζ (f := fun u => -(c1 (k+2) : ℂ) * φ₁ (q (k+1) u))
      (g := fun u => (c2 (k+2) : ℂ) * φ₂ (q k u))
      ((hcont φ₁ _).const_mul _) ((hcont φ₂ _).const_mul _), avg_const_mul, avg_const_mul]
  have hmain : ((k+4).choose 2 : ℂ) *
      (avg N ζ (φ₀ ∘ q (k+2)) + (-(c1 (k+2) : ℂ) * avg N ζ (φ₁ ∘ q (k+1)) +
        (c2 (k+2) : ℂ) * avg N ζ (φ₂ ∘ q k))) =
      φ₀ (Polar.Three.H B (k+2)) - (2/3) * φ₁ (Polar.Three.H B (k+1)) +
        (1/3) * φ₂ (Polar.Three.H B k) := by
    calc
      _ = ((k+4).choose 2 : ℂ) * avg N ζ (φ₀ ∘ q (k+2)) -
          (((k+4).choose 2 : ℂ) * (c1 (k+2) : ℂ)) * avg N ζ (φ₁ ∘ q (k+1)) +
          (((k+4).choose 2 : ℂ) * (c2 (k+2) : ℂ)) * avg N ζ (φ₂ ∘ q k) := by ring
      _ = ((k+4).choose 2 : ℂ) * avg N ζ (φ₀ ∘ q (k+2)) -
          (2/3) * (((k+3).choose 2 : ℂ) * avg N ζ (φ₁ ∘ q (k+1))) +
          (1/3) * (((k+2).choose 2 : ℂ) * avg N ζ (φ₂ ∘ q k)) := by rw [(weights k).1, (weights k).2]; ring
      _ = _ := by
        rw [show ((k+4).choose 2 : ℂ) * avg N ζ (φ₀ ∘ q (k+2)) = _ from h₀,
          show ((k+3).choose 2 : ℂ) * avg N ζ (φ₁ ∘ q (k+1)) = _ from h₁,
          show ((k+2).choose 2 : ℂ) * avg N ζ (φ₂ ∘ q k) = _ from h₂]
  change ((k+4).choose 2 : ℂ) * (avg N ζ (φ₀ ∘ q (k+2)) +
    (-(c1 (k+2) : ℂ) * avg N ζ (φ₁ ∘ q (k+1)) + (c2 (k+2) : ℂ) * avg N ζ (φ₂ ∘ q k))) =
      φ₀ (B^(k+2)).trace / 3
  rw [hmain, Polar.Three.trace_pow, map_add, map_sub]
  rw [← map_ofNat (C : ℂ →+* MvPolynomial G ℂ) 3, ← map_ofNat (C : ℂ →+* MvPolynomial G ℂ) 2, mul_assoc]
  change _ = ((((C 3) * _).coeff e - ((C 2) * _).coeff e) + (_ : MvPolynomial G ℂ).coeff e) / 3
  simp only [φ₀, φ₁, φ₂, LinearMap.comp_apply, LinearMap.mulLeft_apply, lcoeff_apply, coeff_C_mul]
  ring

/-- The finite Appendix C bound in degree three, in squared form, for `Irrep.bias`. -/
theorem three_bias_bound (hd : X.d = 3) (F : Finset G)
    (hf : ∀ g ∈ F, ∃ z : ℂ, X.ρ g = z • (1 : Module.End ℂ X.V)) (hm : 2 ≤ Fᶜ.card) :
    let m := Fᶜ.card
    m.descFactorial 2 * (‖X.bias‖ / ((m+2).choose 2 : ℝ)) ^ 2 ≤
      ((Fintype.card G : ℝ) / 3)^2 * weight (c1 m) (c2 m) *
        (((Fintype.card G : ℝ) / 3 - F.card) / m) ^ (m - 2) := by
  intro m
  let k := m - 2
  have hk : k+2 = m := Nat.sub_add_cancel hm
  obtain ⟨b, hb⟩ := X.exists_frame
  have hcard : Fin X.d ≃ Fin 3 := finCongr hd
  let b₀ := b.reindex hcard
  have hb₀ (i j) : X.aver (b₀ i) (b₀ j) = if i = j then 1 else 0 := by
    simpa [b₀, Equiv.apply_eq_iff_eq] using hb (hcard.symm i) (hcard.symm j)
  let B := groupPencil X.ρ b₀
  let U : (Fin 3 → ℂ) → ℂ := fun u =>
    ((quadratic B u ^ 2 - C (c1 m : ℂ) * quadratic B u * B.trace +
      C (c2 m : ℂ) * Polar.Three.sec B) * quadratic B u ^ k).coeff (Fock.idx Fᶜ)
  let N := m+1
  let : NeZero N := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ N
  have htrace := trace_combined_average hζ B (Fock.idx Fᶜ) k (by omega)
  have htrace' : ((m+2).choose 2 : ℂ) * avg N ζ U = (B^m).trace.coeff (Fock.idx Fᶜ) / 3 := by
    have hkm : k+4 = m+2 := by omega
    simpa only [hkm, hk, U] using htrace
  have hbias := X.norm_bias_remove_scalar b₀ F hf
  have hnorm := congrArg norm htrace'
  rw [norm_mul, norm_div, Complex.norm_natCast, show ‖(3 : ℂ)‖ = 3 by norm_num] at hnorm
  have hchoose : (0 : ℝ) < ((m+2).choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ m+2)
  have hactual : ‖X.bias‖ / ((m+2).choose 2 : ℝ) = ‖avg N ζ U‖ / (m.factorial : ℝ) := by
    rw [hbias, hd]
    change ‖(B^m).trace.coeff (Fock.idx Fᶜ)‖ / (3 * (m.factorial : ℝ)) / _ = _
    rw [div_mul_eq_div_div, ← hnorm]
    field_simp
  rw [hactual]
  let A := ((Fintype.card G : ℝ) / 3)^2 * weight (c1 m) (c2 m) *
        (((Fintype.card G : ℝ) / 3 - F.card) / m) ^ (m - 2)
  have hpoint (u : Fin 3 → ℂ) (hu : (∑ i, ‖u i‖^2) = 1) :
      m.descFactorial 2 * (‖U u‖ / (m.factorial : ℝ)) ^ 2 ≤ A := by
    have h := X.three_directional_bound hd F hf hm b₀ (b₀.equivFun.symm u) (X.unit_coords b₀ hb₀ u hu)
    dsimp only at h
    rw [X.directional_coords b₀ hb₀ u hu] at h
    exact h
  have hdesc : (0 : ℝ) < m.descFactorial 2 := by exact_mod_cast Nat.descFactorial_pos.mpr hm
  have hfac : (0 : ℝ) < m.factorial := by positivity
  have hA : 0 ≤ A := by
    let e : Fin 3 → ℂ := Pi.single 0 1
    have hu : (∑ i, ‖e i‖^2) = 1 := by simp [e, Fin.sum_univ_three, Pi.single_apply]
    exact (by positivity : 0 ≤ (m.descFactorial 2 : ℝ) * (‖U e‖ / (m.factorial : ℝ)) ^ 2).trans (hpoint e hu)
  have hAvg : ‖avg N ζ U‖ ≤ m.factorial * Real.sqrt (A / m.descFactorial 2) := by
    apply norm_avg_le (NeZero.ne N) hζ
    intro u hu
    rw [mul_comm, ← div_le_iff₀ hfac]
    exact (Real.le_sqrt (by positivity) (div_nonneg hA hdesc.le)).mpr
      ((le_div_iff₀ hdesc).mpr (by simpa only [mul_comm] using hpoint u hu))
  change (m.descFactorial 2 : ℝ) * (‖avg N ζ U‖ / (m.factorial : ℝ))^2 ≤ A
  rw [mul_comm (m.descFactorial 2 : ℝ) ((‖avg N ζ U‖ / (m.factorial : ℝ))^2)]
  apply (le_div_iff₀ hdesc).mp
  rw [← Real.sq_sqrt (div_nonneg hA hdesc.le)]
  gcongr
  exact (div_le_iff₀ hfac).mpr (by simpa only [mul_comm] using hAvg)

end TotalProduct.Irrep

#print axioms TotalProduct.Irrep.three_bias_bound
