module

public import Proof.KernelCore
public import Proof.SpinNative
public import Proof.RotNative

@[expose] public section

/-! The two non-kernel computations are isolated in SpinNative and RotNative.
All deductions from their integer equalities are ordinary Lean proofs. -/
open scoped Classical
noncomputable section
namespace TotalProduct
open TP144 TensorTest
universe u

theorem actual_spin : Eval2 := spin_of_check spin_computation

theorem attained (c t : Bool) :
    Fintype.card (W c t) = 144 ∧
    (3:ℝ)^54 * D (W c t) = Cstar ∧
    (∀ y : W c t, allowed y → (point y = D (W c t) ↔ y = 1)) := by
  exact ⟨card c t, (tight_144 (card c t)).mp (sharp_if_evaluated actual_spin rotation_evaluated c t),
    unique_if_evaluated actual_spin rotation_evaluated c t⟩

theorem actual_signed (c t : Bool) :
    signedTwo (centralZ c t) = val2 ∧ signedThree (centralZ c t) = val3 :=
  (values_iff _ _).mp ⟨actual_spin,rotation_evaluated⟩

/-- No per-character estimates or unverified input values are parameters. -/
theorem necessary_constant (B : ℝ)
    (h : ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], score G ≤ B) :
    Cstar ≤ B := by
  have he := h (W false false)
  rw [score,card,scale_144,(attained false false).2.1] at he
  exact he

variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]
theorem quaternion_max (hn : Fintype.card G = 144) (hq : Nonempty (Q ≃* commutator G)) :
    score G = Cstar ∧ (∀ y : G, allowed y → (point y = D G ↔ y = 1)) :=
  candidates_maximize spin_computation rot_computation (candidate_iff.mpr ⟨hn,hq⟩)

theorem tetra_max (hn : Fintype.card G = 144) (hh : Nat.card (commutator G) = 8)
    (X : Irrep G) (hx : Tetra X) : score G = Cstar ∧
    (∀ y : G, allowed y → (point y = D G ↔ y = 1)) := by
  obtain ⟨e⟩ := derived_quaternion hx hh
  exact quaternion_max hn ⟨e.symm⟩

/-- The estimate hypothesis has NOT been proved for all finite groups. -/
theorem global_of_estimates (h : Estimates G) :
    (3 : ℝ) ^ (3 * Fintype.card G) * D G ^ 8 ≤ Cstar ^ 8 ∧
    (score G = Cstar ↔ ∃ c t : Bool, Nonempty (G ≃* W c t)) ∧
    (Fintype.card G ≠ 144 → score G < 2021551/1000000) := by
  obtain ⟨hu,he,hn⟩ := full_conditional h spin_computation rot_computation
  exact ⟨hu,tight_iff.symm.trans he,hn⟩

/-- Conditional optimality, not an unconditional upper bound. -/
theorem least_of_estimates
    (h : ∀ (K : Type) [Group K] [Fintype K] [DecidableEq K], Estimates K) :
    IsLeast {b : ℝ | ∀ (K : Type) [Group K] [Fintype K] [DecidableEq K], score K ≤ b} Cstar :=
  ⟨fun K _ _ _ => upper_iff.mp (full_conditional (h K) spin_computation rot_computation).1,
    fun B hB => necessary_constant B hB⟩

end TotalProduct
