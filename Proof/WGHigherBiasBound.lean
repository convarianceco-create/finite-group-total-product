module

public import Proof.WGHigherDirections
public import Proof.WGCombinedNorm
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section

/-! Appendix C's finite estimate for the actual bias in arbitrary dimension. -/

noncomputable section
open Finset MvPolynomial

namespace TotalProduct.Irrep

open DirectionMoments Fock

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Exact factorial norm divided by `r!`, with the common scaling still in the weights. -/
def appendixNorm (r m : ℕ) : ℝ :=
  (∑ j : Fin (r+1), ‖combinedWeight r m j.val + combinedWeight r m (j.val+1)‖^2) +
    ∑ j : Fin r, ((j.val : ℝ) / ((r-j.val : ℕ) : ℝ)) * ‖combinedWeight r m (j.val+1)‖^2

private theorem traceIntegrand_coefficient_bound (Y : Irrep G) {r : ℕ} (hd : Y.d = r+1)
    (F : Finset G) (hf : ∀ g ∈ F, ∃ z : ℂ, Y.ρ g = z • (1 : Module.End ℂ Y.V)) (hr : r ≤ Fᶜ.card)
    (b : Module.Basis (Fin (r+1)) ℂ Y.V)
    (hb : ∀ i j, Y.aver (b i) (b j) = if i = j then 1 else 0)
    (u : Fin (r+1) → ℂ) (hu : (∑ i, ‖u i‖^2) = 1) :
    let m := Fᶜ.card
    let v := (traceIntegrand (groupPencil Y.ρ b) m u).coeff (idx Fᶜ)
    m.descFactorial r * (‖v‖ / (m.factorial : ℝ))^2 ≤
      ((Fintype.card G : ℝ) / Y.d)^r * appendixNorm r m *
        (((Fintype.card G : ℝ) / Y.d - F.card) / m)^(m-r) := by
  intro m v
  let u₀ := b.equivFun.symm u
  have hunit := Y.unit_frame_coords b hb u hu
  have hne : u₀ ≠ 0 := by
    intro h
    have he : Y.aver u₀ u₀ = 1 := hunit
    rw [h, map_zero] at he
    exact zero_ne_one he
  obtain ⟨c, hc₀, hc⟩ := Y.exists_frame_at hd u₀ hunit
  have hdir : Y.directional u₀ = groupPencil Y.ρ c 0 0 := by
    rw [← hc₀, directional, Y.overlap_eq_entry c hc 0, Y.groupPencil_entry c hc (0,0)]
  have hq : quadratic (groupPencil Y.ρ b) u = groupPencil Y.ρ c 0 0 :=
    (Y.directional_quad b hb u hu).symm.trans hdir
  let p := combinedMinors r 0 (combinedWeight r m)
  have hbind : traceIntegrand (groupPencil Y.ρ b) m u =
      bind₁ (fun ij => ∑ g, C (Y.entry c ij g) * X g) p * Y.directional u₀ ^ (m-r) := by
    rw [traceIntegrand_factored _ _ hr, hq]
    simp_rw [Y.principalMinorSum_groupPencil b c]
    rw [← eval_combinedMinors (groupPencil Y.ρ c) 0 (combinedWeight r m), ← hdir]
    change (aeval (fun ij => groupPencil Y.ρ c ij.1 ij.2) p) * _ = _
    simp only [Y.groupPencil_entry c hc]
    rfl
  have hp := Y.normalized_homogeneous_bound u₀ hne F hf r hr c hc p
    (combinedMinors_homogeneous r 0 (combinedWeight r m))
  have hn : factorialNormSq p = (r.factorial : ℝ) * appendixNorm r m :=
    combinedMinors_normSq r 0 (combinedWeight r m) (combinedWeight_boundary r m)
  change _ ≤ ((Fintype.card G : ℝ) / Y.d)^r * (factorialNormSq p / r.factorial) * _ at hp
  rw [hn, mul_div_cancel_left₀ _ (by positivity : (r.factorial : ℝ) ≠ 0)] at hp
  dsimp only [v]
  rw [hbind]
  simpa only [directional, smul_eq_C_mul] using hp

/-- The finite Appendix C bound, in squared form. The dimension factor on
the left accounts for the normalization of the character. -/
theorem higher_bias_bound (Y : Irrep G) {r : ℕ} (hd : Y.d = r+1)
    (F : Finset G) (hf : ∀ g ∈ F, ∃ z : ℂ, Y.ρ g = z • (1 : Module.End ℂ Y.V)) (hr : r ≤ Fᶜ.card) :
    let m := Fᶜ.card
    m.descFactorial r * ((Y.d : ℝ) * ‖Y.bias‖)^2 ≤
      ((Fintype.card G : ℝ) / Y.d)^r * appendixNorm r m *
        (((Fintype.card G : ℝ) / Y.d - F.card) / m)^(m-r) := by
  intro m
  obtain ⟨b, hb⟩ := Y.exists_frame
  let e : Fin Y.d ≃ Fin (r+1) := finCongr hd
  let b₀ := b.reindex e
  have hb₀ (i j) : Y.aver (b₀ i) (b₀ j) = if i = j then 1 else 0 := by
    simpa [b₀, Equiv.apply_eq_iff_eq] using hb (e.symm i) (e.symm j)
  let N := m+1
  let : NeZero N := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ N
  let f (u : Fin (r+1) → ℂ) : ℂ := (traceIntegrand (groupPencil Y.ρ b₀) m u).coeff (idx Fᶜ)
  let A := ((Fintype.card G : ℝ) / Y.d)^r * appendixNorm r m *
    (((Fintype.card G : ℝ) / Y.d - F.card) / m)^(m-r)
  have hp (u : Fin (r+1) → ℂ) (hu : (∑ i, ‖u i‖^2) = 1) :
      (m.descFactorial r : ℝ) * (‖f u‖ / (m.factorial : ℝ))^2 ≤ A :=
    traceIntegrand_coefficient_bound Y hd F hf hr b₀ hb₀ u hu
  have hm' : (0 : ℝ) < m.descFactorial r := by exact_mod_cast Nat.descFactorial_pos.mpr hr
  have hfac : (0 : ℝ) < m.factorial := by positivity
  have hA : 0 ≤ A := by
    let u : Fin (r+1) → ℂ := Pi.single 0 1
    have hunit : (∑ i, ‖u i‖^2) = 1 := by
      simp [u, Pi.single_apply, apply_ite norm, ite_pow]
    exact (by positivity : 0 ≤ (m.descFactorial r : ℝ) * (‖f u‖ / m.factorial)^2).trans (hp u hunit)
  have hAvg : ‖avg r N ζ f‖ ≤ (m.factorial : ℝ) * Real.sqrt (A / m.descFactorial r) := by
    apply norm_avg_le (NeZero.ne N) hζ
    intro u hu
    rw [mul_comm, ← div_le_iff₀ hfac]
    exact (Real.le_sqrt (by positivity) (div_nonneg hA hm'.le)).mpr
      ((le_div_iff₀ hm').mpr (by simpa only [mul_comm] using hp u hu))
  have hBias : ‖Y.bias‖ = ‖avg r N ζ f‖ / ((Y.d : ℝ) * (m.factorial : ℝ)) :=
    Y.norm_bias_eq_avg_trace hζ b₀ F hf (by omega)
  have hD : (0 : ℝ) < Y.d := by exact_mod_cast Y.d_pos
  have hEq : (Y.d : ℝ) * ‖Y.bias‖ = ‖avg r N ζ f‖ / (m.factorial : ℝ) := by
    rw [hBias]
    field_simp
  change (m.descFactorial r : ℝ) * ((Y.d : ℝ)*‖Y.bias‖)^2 ≤ A
  rw [hEq, mul_comm (m.descFactorial r : ℝ) ((‖avg r N ζ f‖ / (m.factorial : ℝ))^2)]
  apply (le_div_iff₀ hm').mp
  rw [← Real.sq_sqrt (div_nonneg hA hm'.le)]
  gcongr
  exact (div_le_iff₀ hfac).mpr (by simpa only [mul_comm] using hAvg)

end TotalProduct.Irrep

#print axioms TotalProduct.Irrep.higher_bias_bound
