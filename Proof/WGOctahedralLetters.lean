module

public import Proof.Spin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.LinearCombination

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The twenty-four unit-quaternion lifts of the signed permutations of the
three Pauli axes that have positive determinant. -/
noncomputable section
namespace TP144.Qu.Octahedral
open Complex

def pauliQuad : Fin 3 → Quad := ![⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩]
def pauli (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ := spin (pauliQuad i)

private def negQuad (q : Quad) : Quad := ⟨-q.w,-q.x,-q.y,-q.z⟩

def signedQuad (a : Fin 3 × Bool) : Quad := if a.2 then negQuad (pauliQuad a.1) else pauliQuad a.1
def signedPauli (a : Fin 3 × Bool) : Matrix (Fin 2) (Fin 2) ℂ := spin (signedQuad a)

theorem signedPauli_false (i : Fin 3) : signedPauli (i,false) = pauli i := rfl

theorem signedPauli_true (i : Fin 3) : signedPauli (i,true) = -pauli i := by
  unfold signedPauli signedQuad pauli
  simp only [ite_true]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [spin,negQuad] <;> ring

def lift : Fin 24 → Quad := ![
  ⟨1,0,0,0⟩,
  ⟨0,1,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,1⟩,
  ⟨0,1,1,0⟩, ⟨0,1,-1,0⟩, ⟨0,1,0,1⟩, ⟨0,1,0,-1⟩, ⟨0,0,1,1⟩, ⟨0,0,1,-1⟩,
  ⟨1,1,1,1⟩, ⟨1,1,1,-1⟩, ⟨1,1,-1,1⟩, ⟨1,1,-1,-1⟩,
  ⟨1,-1,1,1⟩, ⟨1,-1,1,-1⟩, ⟨1,-1,-1,1⟩, ⟨1,-1,-1,-1⟩,
  ⟨1,1,0,0⟩, ⟨1,-1,0,0⟩, ⟨1,0,1,0⟩, ⟨1,0,-1,0⟩, ⟨1,0,0,1⟩, ⟨1,0,0,-1⟩]

def lengthSq (q : Quad) : ℤ := q.w^2 + q.x^2 + q.y^2 + q.z^2
def denominator (j : Fin 24) : ℝ := Real.sqrt (lengthSq (lift j))
def letter (j : Fin 24) : Matrix (Fin 2) (Fin 2) ℂ := ((denominator j : ℂ)⁻¹) • spin (lift j)

abbrev AxisPair := {p : (Fin 3 × Bool) × (Fin 3 × Bool) // p.1.1 ≠ p.2.1}

private def fits (p : AxisPair) (j : Fin 24) : Prop :=
  qm (lift j) (pauliQuad 0) = qm (signedQuad p.val.1) (lift j) ∧
    qm (lift j) (pauliQuad 1) = qm (signedQuad p.val.2) (lift j)

private instance (p : AxisPair) (j : Fin 24) : Decidable (fits p j) := by unfold fits; infer_instance

set_option maxHeartbeats 3000000 in
private theorem table_onto : ∀ p : AxisPair, ∃ j : Fin 24, fits p j := by decide +kernel

theorem lengthSq_lift_pos : ∀ j : Fin 24, 0 < lengthSq (lift j) := by decide +kernel

private theorem spin_det (q : Quad) : (spin q).det = (lengthSq q : ℂ) := by
  rw [Matrix.det_fin_two]
  change ((q.w : ℂ) + q.x*I)*((q.w : ℂ) - q.x*I) -
    ((q.y : ℂ) + q.z*I)*(-(q.y : ℂ) + q.z*I) = (lengthSq q : ℂ)
  simp only [lengthSq, Int.cast_add, Int.cast_pow]
  linear_combination (-((q.x : ℂ)^2 + (q.z : ℂ)^2)) * Complex.I_sq

theorem letter_det (j : Fin 24) : (letter j).det = 1 := by
  have hp : 0 < (lengthSq (lift j) : ℝ) := by exact_mod_cast lengthSq_lift_pos j
  have h : (denominator j)^2 = (lengthSq (lift j) : ℝ) := Real.sq_sqrt hp.le
  have hC : (denominator j : ℂ)^2 = (lengthSq (lift j) : ℂ) := by exact_mod_cast h
  unfold letter
  rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hC, spin_det]
  exact inv_mul_cancel₀ (Int.cast_ne_zero.mpr (lengthSq_lift_pos j).ne')

def indexOf (p : AxisPair) : Fin 24 := (table_onto p).choose

private theorem index_fits (p : AxisPair) : fits p (indexOf p) := (table_onto p).choose_spec

theorem index_intertwines (p : AxisPair) :
    letter (indexOf p)*pauli 0 = signedPauli p.val.1*letter (indexOf p) ∧
      letter (indexOf p)*pauli 1 = signedPauli p.val.2*letter (indexOf p) := by
  obtain ⟨h₀,h₁⟩ := index_fits p
  constructor
  · rw [letter,pauli,signedPauli,smul_mul_assoc,mul_smul_comm,← spin_mul,← spin_mul,h₀]
  · rw [letter,pauli,signedPauli,smul_mul_assoc,mul_smul_comm,← spin_mul,← spin_mul,h₁]

private theorem card_pairs : Fintype.card AxisPair = 24 := by decide +kernel

theorem indexOf_injective : Function.Injective indexOf := by
  intro a b hab
  obtain ⟨ha₀,ha₁⟩ := index_fits a
  obtain ⟨hb₀,hb₁⟩ := index_fits b
  rw [hab] at ha₀ ha₁
  have check : ∀ (j : Fin 24) (p q : AxisPair), fits p j → fits q j → p = q := by
    decide +kernel
  exact check (indexOf b) a b ⟨ha₀,ha₁⟩ ⟨hb₀,hb₁⟩

theorem indexOf_surjective : Function.Surjective indexOf :=
  ((Fintype.bijective_iff_injective_and_card indexOf).mpr ⟨indexOf_injective, by rw [card_pairs,Fintype.card_fin]⟩).2

private theorem scalar_commutant (M : Matrix (Fin 2) (Fin 2) ℂ)
    (h₀ : M*pauli 0 = pauli 0*M) (h₁ : M*pauli 1 = pauli 1*M) :
    ∃ z : ℂ, M = z • 1 := by
  have h01 := congrArg (fun Q : Matrix (Fin 2) (Fin 2) ℂ => Q 0 1) h₀
  have h10 := congrArg (fun Q : Matrix (Fin 2) (Fin 2) ℂ => Q 1 0) h₀
  have h00 := congrArg (fun Q : Matrix (Fin 2) (Fin 2) ℂ => Q 0 1) h₁
  simp [pauli,pauliQuad,spin,Matrix.mul_apply,Fin.sum_univ_two] at h01 h10 h00
  have hi : (2 : ℂ)*Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hB : M 0 1 = 0 := (mul_eq_zero.mp
    (show (2*Complex.I)*(M 0 1) = 0 by linear_combination -h01)).resolve_left hi
  have hC : M 1 0 = 0 := (mul_eq_zero.mp
    (show (2*Complex.I)*(M 1 0) = 0 by linear_combination h10)).resolve_left hi
  refine ⟨M 0 0,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hB,hC,h00,smul_eq_mul]

theorem phase_of_intertwines (M : Matrix (Fin 2) (Fin 2) ℂ) (hdet : ‖M.det‖ = 1) (p : AxisPair)
    (h₀ : M*pauli 0 = signedPauli p.val.1*M) (h₁ : M*pauli 1 = signedPauli p.val.2*M) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ M = z • letter (indexOf p) := by
  let A := letter (indexOf p)
  have hdetA : A.det = 1 := letter_det _
  have hUnit : IsUnit A.det := by rw [hdetA]; exact isUnit_one
  have hleft : A⁻¹*A = 1 := Matrix.nonsing_inv_mul _ hUnit
  have hright : A*A⁻¹ = 1 := Matrix.mul_nonsing_inv _ hUnit
  have changeSide (B C : Matrix (Fin 2) (Fin 2) ℂ) (h : A*B = C*A) : A⁻¹*C = B*A⁻¹ := by
    calc
      _ = (A⁻¹*(C*A))*A⁻¹ := by rw [← mul_assoc A⁻¹ C, mul_assoc, hright, mul_one]
      _ = B*A⁻¹ := by rw [← h, ← mul_assoc A⁻¹ A, hleft,one_mul]
  obtain ⟨ha,hb⟩ := index_intertwines p
  have hComm (B C : Matrix (Fin 2) (Fin 2) ℂ) (h : M*B = C*M) (h' : A*B = C*A) :
      (A⁻¹*M)*B = B*(A⁻¹*M) := by rw [mul_assoc,h,← mul_assoc,changeSide B C h',mul_assoc]
  obtain ⟨z,hz⟩ := scalar_commutant (A⁻¹*M) (hComm _ _ h₀ ha) (hComm _ _ h₁ hb)
  have hM : M = z • A := by
    have h := congrArg (A*·) hz
    rwa [← mul_assoc,hright,one_mul,mul_smul_comm,mul_one] at h
  have hzNorm : ‖z‖ = 1 := by
    rw [hM,Matrix.det_smul,Fintype.card_fin,hdetA,mul_one,norm_pow] at hdet
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by decide : (2:ℕ) ≠ 0)).mp hdet
  exact ⟨z,hzNorm,hM⟩

end TP144.Qu.Octahedral

#print axioms TP144.Qu.Octahedral.phase_of_intertwines

