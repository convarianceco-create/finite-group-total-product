module

public import Proof.WGScalarBias
public import Proof.WGTraceGenerating

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The exact Appendix C averaging identity for actual biases in arbitrary dimension. -/

noncomputable section
open Finset

namespace TotalProduct.DirectionMoments

variable {d : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]

private def minorWeight (B : Matrix (Fin (d+1)) (Fin (d+1)) R) (j : ℕ) : R :=
  ((d+1 : R) - j) * ((-1)^j * principalMinorSum B j)

/-- Directional trace integrand before extracting the squarefree coefficient. -/
def traceIntegrand (B : Matrix (Fin (d+1)) (Fin (d+1)) R) (m : ℕ) (u : Fin (d+1) → ℂ) : R :=
  ∑ ij ∈ antidiagonal m, ((ij.2+d).choose d : ℂ) • (minorWeight B ij.1 * quadratic B u ^ ij.2)

theorem avg_traceIntegrand {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (B : Matrix (Fin (d+1)) (Fin (d+1)) R) (φ : R →ₗ[ℂ] ℂ) (m : ℕ) (hm : m < N) :
    avg d N ζ (fun u => φ (traceIntegrand B m u)) = φ ((B^m).trace) := by
  let ψ (j : ℕ) := φ.comp (LinearMap.mulLeft ℂ (minorWeight B j))
  have he (u : Fin (d+1) → ℂ) : φ (traceIntegrand B m u) = ∑ ij ∈ antidiagonal m,
      ((ij.2+d).choose d : ℂ) * ψ ij.1 (quadratic B u ^ ij.2) := by
    simp only [traceIntegrand, map_sum, LinearMap.map_smul, smul_eq_mul, ψ, LinearMap.comp_apply,
      LinearMap.mulLeft_apply]
  simp_rw [he]
  rw [avg_sum d N ζ (antidiagonal m) (fun ij u => ((ij.2+d).choose d : ℂ) * ψ ij.1 (quadratic B u ^ ij.2))
    (fun ij _ => (continuous_quadratic_pow B (ψ ij.1) ij.2).const_mul _)]
  rw [trace_power_minors, map_sum]
  refine sum_congr rfl fun ij hij => ?_
  rw [avg_const_mul]
  have hk : ij.2 < N := by have := mem_antidiagonal.mp hij; omega
  exact avg_quadratic_pow hζ B (ψ ij.1) ij.2 hk

end TotalProduct.DirectionMoments

namespace TotalProduct.Irrep

open DirectionMoments MvPolynomial

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The actual ordering bias, after scalar deletion, equals the normalized
average of squarefree coefficients of the combined directional integrand. -/
theorem norm_bias_eq_avg_trace (Y : Irrep G) {d N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (b : Module.Basis (Fin (d+1)) ℂ Y.V)
    (F : Finset G) (hf : ∀ g ∈ F, ∃ z : ℂ, Y.ρ g = z • (1 : Module.End ℂ Y.V)) (hN : Fᶜ.card < N) :
    ‖Y.bias‖ = ‖avg d N ζ (fun u => (traceIntegrand (groupPencil Y.ρ b) Fᶜ.card u).coeff (Fock.idx Fᶜ))‖ /
      ((Y.d : ℝ) * Fᶜ.card.factorial) := by
  have h := avg_traceIntegrand hζ (groupPencil Y.ρ b) (lcoeff ℂ (Fock.idx Fᶜ)) Fᶜ.card hN
  change avg d N ζ (fun u => (traceIntegrand (groupPencil Y.ρ b) Fᶜ.card u).coeff (Fock.idx Fᶜ)) =
    ((groupPencil Y.ρ b) ^ Fᶜ.card).trace.coeff (Fock.idx Fᶜ) at h
  rw [h]
  exact Y.norm_bias_remove_scalar b F hf

end TotalProduct.Irrep

#print axioms TotalProduct.DirectionMoments.avg_traceIntegrand
#print axioms TotalProduct.Irrep.norm_bias_eq_avg_trace
