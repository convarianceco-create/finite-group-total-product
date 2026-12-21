module

public import Proof.WGThreeSmallCounts
public import Mathlib.GroupTheory.SpecificGroups.Alternating

@[expose] public section

/-! Signed tetrahedral frames label the twenty-four permutations of four points. -/
namespace TP144.Rot
open Polar MvPolynomial Finset
open Equiv.Perm

namespace Symmetric

abbrev Label := (Bool × Bool) × Equiv.Perm (Fin 3)

def diagonalPerm : Bool × Bool → Equiv.Perm (Fin 4)
  | (false, false) => 1
  | (false, true) => Equiv.swap 0 1 * Equiv.swap 2 3
  | (true, false) => Equiv.swap 0 2 * Equiv.swap 1 3
  | (true, true) => Equiv.swap 0 3 * Equiv.swap 1 2

def axisPerm (π : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 4) where
  toFun := Fin.cases 0 (fun i => (π i).succ)
  invFun := Fin.cases 0 (fun i => (π.symm i).succ)
  left_inv i := Fin.cases rfl (fun j => by simp) i
  right_inv i := Fin.cases rfl (fun j => by simp) i

def perm (s : Label) : Equiv.Perm (Fin 4) := diagonalPerm s.1 * axisPerm s.2

def diagLabel : Fin 4 → Bool × Bool :=
  ![(false, false), (false, true), (true, false), (true, true)]

def combine (s t : Label) : Label :=
  (diagLabel ((perm s * perm t) 0), s.2 * t.2)

def labelOne : Label := ((false, false), 1)

theorem perm_one : perm labelOne = 1 := by decide +kernel

theorem perm_mul : ∀ s t, perm (combine s t) = perm s * perm t := by decide +kernel

theorem perm_injective : Function.Injective perm := by
  change ∀ s t : Label, perm s = perm t → s = t
  decide +kernel

noncomputable def labels : Label ≃ Equiv.Perm (Fin 4) :=
  Equiv.ofBijective perm ((Fintype.bijective_iff_injective_and_card perm).mpr
    ⟨perm_injective, by simp [Label, Fintype.card_perm, Nat.factorial_succ]⟩)

def entryZ (s : Label) (i j : Fin 3) : ℤ :=
  if s.2 j = i then axisSign (symbolQ s.1) i else 0

def matrixZ (s : Label) : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of (entryZ s)

private theorem matrixZ_mul (s t : Label) : matrixZ (combine s t) = matrixZ s * matrixZ t := by
  have h : ∀ s t : Label, ∀ i j : Fin 3,
      entryZ (combine s t) i j =
        entryZ s i 0 * entryZ t 0 j + entryZ s i 1 * entryZ t 1 j + entryZ s i 2 * entryZ t 2 j := by
    decide +kernel
  ext i j
  simpa only [matrixZ, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_three] using h s t i j

private theorem matrixZ_one : matrixZ labelOne = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

noncomputable def model : Equiv.Perm (Fin 4) →* Matrix (Fin 3) (Fin 3) ℂ where
  toFun p := (Int.castRingHom ℂ).mapMatrix (matrixZ (labels.symm p))
  map_one' := by
    have h : labels.symm 1 = labelOne := labels.symm_apply_eq.mpr perm_one.symm
    simp only [h, matrixZ_one, map_one]
  map_mul' p q := by
    have h : labels.symm (p * q) = combine (labels.symm p) (labels.symm q) := by
      apply labels.injective
      rw [Equiv.apply_symm_apply]
      change p * q = perm (combine (labels.symm p) (labels.symm q))
      rw [perm_mul]
      exact congrArg₂ (· * ·) (labels.apply_symm_apply p).symm (labels.apply_symm_apply q).symm
    simp only [h, matrixZ_mul, map_mul]

theorem model_trace_even (p : Equiv.Perm (Fin 4)) (hp : Equiv.Perm.sign p = 1) :
    Matrix.trace (model p) = if p = 1 then 3 else if p^2 = 1 then -1 else 0 := by
  have h : ∀ s : Label, Equiv.Perm.sign (perm s) = 1 →
      Matrix.trace (matrixZ s) = if perm s = 1 then (3 : ℤ) else if (perm s)^2 = 1 then -1 else 0 := by
    decide +kernel
  let s := labels.symm p
  have hs : perm s = p := labels.apply_symm_apply p
  have ht : Matrix.trace (model p) = (Int.castRingHom ℂ) (Matrix.trace (matrixZ s)) := by
    simp [model, s, Matrix.trace, Matrix.diag, map_sum]
  rw [ht, h s (hs ▸ hp), hs]
  split_ifs <;> norm_num

def pattern (i : Fin 6) : Equiv.Perm (Fin 3) :=
  ![1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
      Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 0 2 * Equiv.swap 1 2] i

noncomputable def patternEquiv : Fin 6 ≃ Equiv.Perm (Fin 3) :=
  Equiv.ofBijective pattern ((Fintype.bijective_iff_injective_and_card pattern).mpr
    ⟨by change ∀ i j : Fin 6, pattern i = pattern j → i = j; decide +kernel,
      by simp [Fintype.card_perm, Nat.factorial_succ]⟩)

noncomputable section

def entryVar (p : Equiv.Perm (Fin 3)) (i : Fin 3) : Forms := X (i, p.symm i)

private theorem form (b : Bool × Bool) (p : Equiv.Perm (Fin 3)) :
    letterForm (model (labels (b,p))) =
      ∑ i, C (axisSign (symbolQ b) i : ℂ) * entryVar p i := by
  simp only [model, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.symm_apply_apply]
  rw [letterForm, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp [matrixZ, entryZ, entryVar, p.eq_symm_apply.symm, apply_ite C, ite_mul]

private theorem sign_block (p : Equiv.Perm (Fin 3)) :
    (∏ b : Bool × Bool, letterForm (model (labels (b,p)))) =
      quartic (entryVar p 0) (entryVar p 1) (entryVar p 2) := by
  let renameCol (k : Entries) : Entries := (k.1, p.symm k.2)
  have hx (i : Fin 3) : rename renameCol (x 0 i) = entryVar p i := by
    have h : col i 0 = i := ((col_iff i i 0).mp (by simp)).symm
    simp [x, entryVar, renameCol, h]
  have h := congrArg (rename renameCol) (signs 0)
  simp only [form, TP144.Rot.form, map_prod, map_sum, map_mul, rename_C, quartic,
    map_add, map_sub, map_pow, map_ofNat, hx] at h ⊢
  exact h

theorem product_forms :
    (∏ p : Equiv.Perm (Fin 4), letterForm (model p)) =
      ∏ k : Fin 6, quartic (entryVar (pattern k) 0) (entryVar (pattern k) 1) (entryVar (pattern k) 2) := by
  rw [← labels.prod_comp (fun p => letterForm (model p)), Fintype.prod_prod_type, prod_comm]
  simp_rw [sign_block]
  exact (patternEquiv.prod_comp _).symm

end

end Symmetric
end TP144.Rot

#print axioms TP144.Rot.Symmetric.model_trace_even
#print axioms TP144.Rot.Symmetric.product_forms
