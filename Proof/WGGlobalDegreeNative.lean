module

public import Proof.WGGlobalDegreeReduction
public import Proof.WGRotationNativeGrid
public import Proof.WGThreeSymmetricNative
public import Proof.WGSpinGridBounds
public import Proof.WGSpinGridChecks
public import Proof.NativeCore

@[expose] public section

/-! Conditional global conclusions with the finite integer comparisons evaluated. -/

namespace TotalProduct
open TP144

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem global_of_global_degree (h : GlobalDegreeEstimates G) :
    (3 : ℝ) ^ (3 * Fintype.card G) * D G ^ 8 ≤ Cstar ^ 8 ∧
    (score G = Cstar ↔ ∃ c t : Bool, Nonempty (G ≃* W c t)) ∧
    (Fintype.card G ≠ 144 → score G < 2021551/1000000) := by
  obtain ⟨hu,he,hn⟩ := full_conditional_of_global_degree h Rot.rotationGridChecksNative
    Rot.Symmetric.symmetric_check_native spin_computation rot_computation
  exact ⟨hu,tight_iff.symm.trans he,hn⟩

theorem least_of_global_degree
    (h : ∀ (K : Type) [Group K] [Fintype K] [DecidableEq K], GlobalDegreeEstimates K) :
    IsLeast {b : ℝ | ∀ (K : Type) [Group K] [Fintype K] [DecidableEq K], score K ≤ b} Cstar :=
  ⟨fun K _ _ _ => upper_iff.mp (global_of_global_degree (h K)).1,
    fun B hB => necessary_constant B hB⟩

theorem spinGridChecksNative : Qu.SpinGridChecks := by
  intro r hr₁ hr₂
  interval_cases r
  · exact Qu.spinRowCheck24
  · exact Qu.spinRowCheck48
  · exact Qu.spinRowCheck72
  · exact Qu.spinRowCheck96
  · exact Qu.spinRowCheck120
  · exact Qu.spinRowCheck144_of_check spin_computation

theorem score_lt_quaternion_below_144 (X : Irrep G) (hx : TensorTest.Tetra X)
    (hc : Nat.card (commutator G) = 8) (hn : Fintype.card G < 144) :
    score G < 2021551/1000000 :=
  score_lt_quaternion_of_spin_grid spinGridChecksNative Rot.rotationGridChecksNative X hx hc hn

/-- The global conclusion with only the remaining two-dimensional estimates as hypotheses. -/
theorem global_of_remaining_two
    (ordinary : ∀ Y : Irrep G, ¬ TensorTest.Tetra Y → Y.d = 2 →
      Nat.card (G ⧸ Y.scalarSubgroup) ≠ 4 → 4 ∣ Fintype.card G → load Y ≤ 2005/1000)
    (exceptional : ∀ Y : Irrep G, TensorTest.Tetra Y → Fintype.card G ≠ 24 →
      (144 < Fintype.card G ∨ (Nat.card (commutator G) ≠ 8 ∧
        ¬ Nonempty ((G ⧸ Y.scalarSubgroup) ≃* alternatingGroup (Fin 4)))) →
      load Y ≤ 2 * halfCap (Fintype.card G)) :
    (3 : ℝ) ^ (3 * Fintype.card G) * D G ^ 8 ≤ Cstar ^ 8 ∧
    (score G = Cstar ↔ ∃ c t : Bool, Nonempty (G ≃* W c t)) ∧
    (Fintype.card G ≠ 144 → score G < 2021551/1000000) :=
  global_of_global_degree (global_degree_estimates_of_spin_grid spinGridChecksNative ordinary exceptional)

end TotalProduct

#print axioms TotalProduct.global_of_global_degree
#print axioms TotalProduct.least_of_global_degree
#print axioms TotalProduct.spinGridChecksNative
#print axioms TotalProduct.score_lt_quaternion_below_144
#print axioms TotalProduct.global_of_remaining_two
