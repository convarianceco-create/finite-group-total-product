import Saturation
import DerivedQuaternion
import Mathlib.LinearAlgebra.Trace

/-! The three nontrivial simultaneous eigenspaces on the derived group. -/

noncomputable section
open LinearMap

namespace TotalProduct.Irrep

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private def involutionProjection (A : Module.End ℂ V) : Module.End ℂ V :=
  (1/2 : ℂ) • (1+A)

omit [FiniteDimensional ℂ V] in
private theorem involutionProjection_idempotent {A : Module.End ℂ V} (ha : A*A = 1) :
    IsIdempotentElem (involutionProjection A) := by
  have h : (1+A)*(1+A) = (2 : ℂ) • (1+A) := by
    simp only [add_mul, mul_add, one_mul, mul_one, ha, two_smul]
    abel
  unfold IsIdempotentElem involutionProjection
  rw [smul_mul_smul_comm, h, smul_smul]
  norm_num

theorem of_involution_trace_full {A : Module.End ℂ V} (ha : A*A = 1)
    (ht : trace ℂ V A = Module.finrank ℂ V) : A = 1 := by
  have hA : (-A)*(-A) = 1 := by simpa only [neg_mul_neg] using ha
  have h := involutionProjection_idempotent hA
  have hzero : trace ℂ V (involutionProjection (-A)) = 0 := by
    simp [involutionProjection, ht]
  have he := h.eq_zero_of_trace_eq_zero hzero
  rw [involutionProjection, smul_eq_zero] at he
  rcases he with he | he
  · norm_num at he
  exact (sub_eq_zero.mp (show (1 : Module.End ℂ V)-A = 0 by simpa [sub_eq_add_neg] using he)).symm

/-- A simultaneous sign projection for two commuting involutions. -/
def jointSignProjection (A B : Module.End ℂ V) (s t : Bool) : Module.End ℂ V :=
  involutionProjection (if s then -A else A) * involutionProjection (if t then -B else B)

theorem jointSignProjection_finrank {A B : Module.End ℂ V}
    (ha : A*A = 1) (hb : B*B = 1) (hab : Commute A B) (hd : Module.finrank ℂ V = 3)
    (hA : trace ℂ V A = -1) (hB : trace ℂ V B = -1) (hAB : trace ℂ V (A*B) = -1)
    (s t : Bool) : Module.finrank ℂ (range (jointSignProjection A B s t)) =
      if s || t then 1 else 0 := by
  let A' := if s then -A else A
  let B' := if t then -B else B
  have a2 : A'*A' = 1 := by cases s <;> simp [A', ha]
  have b2 : B'*B' = 1 := by cases t <;> simp [B', hb]
  have hcomm : Commute A' B' := by
    cases s <;> cases t
    · exact hab
    · exact hab.neg_right
    · exact hab.neg_left
    · exact hab.neg_left.neg_right
  have hc : Commute (involutionProjection A') (involutionProjection B') := by
    apply Commute.smul_left
    apply Commute.smul_right
    exact (Commute.one_left (1+B')).add_left ((Commute.one_right A').add_right hcomm)
  have he : IsIdempotentElem (jointSignProjection A B s t) :=
    IsIdempotentElem.mul_of_commute hc (involutionProjection_idempotent a2) (involutionProjection_idempotent b2)
  have hr : trace ℂ V (jointSignProjection A B s t) = (Module.finrank ℂ (range (jointSignProjection A B s t)) : ℂ) :=
    (he.isProj_range _).trace
  have ht' : trace ℂ V (jointSignProjection A B s t) = ((if s || t then 1 else 0 : ℕ) : ℂ) := by
    cases s <;> cases t <;>
      norm_num [jointSignProjection, involutionProjection, smul_mul_smul_comm, add_mul, mul_add,
        hd, hA, hB, hAB]
  exact_mod_cast hr.symm.trans ht'

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem rotation_derived_sign_ranks (X Z : Irrep G) (hx : TensorTest.Tetra X)
    (hc : Nat.card (commutator G) = 8) (hd : Z.d = 3) :
    ∃ a b : commutator G,
      ∀ s t : Bool,
        Module.finrank ℂ (range (jointSignProjection (Z.ρ a) (Z.ρ b) s t)) =
          if s || t then 1 else 0 := by
  obtain ⟨E⟩ := TensorTest.derived_quaternion hx hc
  let e := E.symm
  let α : QuaternionGroup 2 := QuaternionGroup.a 1
  let β : QuaternionGroup 2 := QuaternionGroup.xa 0
  let γ : QuaternionGroup 2 := QuaternionGroup.a 2
  let a := e α
  let b := e β
  let c := e γ
  let ρ := Z.ρ.comp (commutator G).subtype
  have hco : c ≠ 1 := fun h => (by decide : γ ≠ 1) (e.injective (h.trans (map_one e).symm))
  have hcc : c*c = 1 := by rw [← map_mul, show γ*γ = 1 by decide, map_one]
  have ha : a*a = c := by rw [← map_mul, show α*α = γ by decide]
  have hb : b*b = c := by rw [← map_mul, show β*β = γ by decide]
  have hab : a*b = c * (b*a) := by rw [← map_mul, ← map_mul, ← map_mul, show α*β = γ*(β*α) by decide]
  have hr (g : commutator G) := TensorTest.rotation_restriction hx hc hco hcc Z hd g
  have htr (g : commutator G) (h1 : g ≠ 1) (h2 : g ≠ c) : trace ℂ Z.V (ρ g) = -1 := by
    have h1' : (g : G) ≠ 1 := fun h => h1 (Subtype.ext h)
    have h2' : (g : G) ≠ c := fun h => h2 (Subtype.ext h)
    change Z.χ (g : G) = -1
    simpa only [ite_eq_right h1', ite_eq_right h2', add_zero, zero_sub] using hr g
  have hA : trace ℂ Z.V (ρ a) = -1 := htr a
    (fun h => (by decide : α ≠ 1) (e.injective (h.trans (map_one e).symm)))
    (fun h => (by decide : α ≠ γ) (e.injective h))
  have hB : trace ℂ Z.V (ρ b) = -1 := htr b
    (fun h => (by decide : β ≠ 1) (e.injective (h.trans (map_one e).symm)))
    (fun h => (by decide : β ≠ γ) (e.injective h))
  have hAB : trace ℂ Z.V (ρ a * ρ b) = -1 := by
    rw [← map_mul]
    exact htr _ (fun h => (by decide : α*β ≠ 1) (e.injective ((map_mul e _ _).trans (h.trans (map_one e).symm))))
      (fun h => (by decide : α*β ≠ γ) (e.injective ((map_mul e _ _).trans h)))
  have hC : ρ c = 1 := by
    apply of_involution_trace_full
    · rw [← map_mul, hcc, map_one]
    · have he : (c : G) ≠ 1 := fun h => hco (Subtype.ext h)
      have ht := hr c
      rw [ite_eq_right he, ite_eq_left rfl] at ht
      change trace ℂ Z.V (ρ c) = _ at ht
      rw [show Module.finrank ℂ Z.V = 3 from hd]
      norm_num at ht ⊢
      exact ht
  have ha' : ρ a * ρ a = 1 := by rw [← map_mul, ha, hC]
  have hb' : ρ b * ρ b = 1 := by rw [← map_mul, hb, hC]
  have hab' : Commute (ρ a) (ρ b) := by
    change ρ a * ρ b = ρ b * ρ a
    rw [← map_mul, hab, map_mul, hC, one_mul, map_mul]
  exact ⟨a, b, jointSignProjection_finrank ha' hb' hab' hd hA hB hAB⟩

end TotalProduct.Irrep

#print axioms TotalProduct.Irrep.of_involution_trace_full
#print axioms TotalProduct.Irrep.jointSignProjection_finrank
#print axioms TotalProduct.Irrep.rotation_derived_sign_ranks
