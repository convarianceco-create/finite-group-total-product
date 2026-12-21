module

public import Proof.WGMinorPivot

@[expose] public section

/-! Split the signed principal minors by the status of the distinguished row. -/

noncomputable section
open Finset MvPolynomial

namespace TotalProduct.Fock

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "P" => MvPolynomial (I × I) ℂ

def minorSign (T : MinorTerm I) : ℂ := ((Equiv.Perm.sign T.perm : ℤ) : ℂ)

def minorMonomial (T : MinorTerm I) : P := monomial (idx T.edges) (minorSign T)

omit [Fintype I] in
theorem minorMonomial_eq (T : MinorTerm I) :
    minorMonomial T = Equiv.Perm.sign T.perm • (monomial (idx T.edges) 1 : P) := by
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, smul_eq_C_mul, C_mul_monomial, mul_one]
  rfl

def awayMinors (a : I) (j : ℕ) : P :=
  ∑ s ∈ ((univ : Finset I).erase a).powersetCard j, ∑ σ : Equiv.Perm s, minorMonomial ⟨s,σ⟩

/-- `j` is the number of remaining rows alongside the moving pivot. -/
def movingMinors (a : I) (j : ℕ) : P :=
  ∑ s ∈ ((univ : Finset I).erase a).powersetCard j,
    ∑ σ : {σ : Equiv.Perm (insert a s : Finset I) // σ (MinorTerm.pivot a s) ≠ MinorTerm.pivot a s},
      minorMonomial ⟨insert a s, σ.val⟩

private theorem not_mem_of_away (a : I) {s : Finset I} {j : ℕ}
    (hs : s ∈ ((univ : Finset I).erase a).powersetCard j) : a ∉ s :=
  fun h => (notMem_erase a _) ((mem_powersetCard.mp hs).1 h)

omit [Fintype I] in
theorem fixed_minor_monomial (a : I) (T : MinorTerm I) (ha : a ∉ T.rows) :
    minorMonomial (T.addFixed a ha) = X (a,a) * minorMonomial T := by
  have h₀ : (a,a) ∉ T.edges := fun h => ha (T.rows_of_edges ▸ mem_image_of_mem Prod.fst h)
  have hidx : idx (insert (a,a) T.edges) = Finsupp.single (a,a) 1 + idx T.edges := by
    simp [idx, sum_insert h₀]
  unfold minorMonomial minorSign
  rw [MinorTerm.addFixed_sign, MinorTerm.addFixed_edges, hidx, X, monomial_mul_monomial, one_mul]

omit [Fintype I] in
private theorem inserted_minors (a : I) (s : Finset I) (ha : a ∉ s) :
    (∑ σ : Equiv.Perm (insert a s : Finset I), minorMonomial ⟨insert a s,σ⟩) =
      X (a,a) * (∑ σ : Equiv.Perm s, minorMonomial ⟨s,σ⟩) +
      ∑ σ : {σ : Equiv.Perm (insert a s : Finset I) // σ (MinorTerm.pivot a s) ≠ MinorTerm.pivot a s},
        minorMonomial ⟨insert a s, σ.val⟩ := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun σ : Equiv.Perm (insert a s : Finset I) =>
    σ (MinorTerm.pivot a s) = MinorTerm.pivot a s) (fun σ => minorMonomial ⟨insert a s,σ⟩)]
  congr 1
  rw [← (MinorTerm.fixedEquiv a s ha).sum_comp, mul_sum]
  exact sum_congr rfl fun σ _ => fixed_minor_monomial a ⟨s,σ⟩ ha

theorem principalMinorSum_split (r j : ℕ) (a : Fin (r+1)) :
    DirectionMoments.principalMinorSum (Matrix.mvPolynomialX (Fin (r+1)) (Fin (r+1)) ℂ) (j+1) =
      awayMinors a (j+1) + (X (a,a) * awayMinors a j + movingMinors a j) := by
  classical
  let W := (univ : Finset (Fin (r+1))).erase a
  have hWa : a ∉ W := notMem_erase a _
  have hsplit : (univ : Finset (Fin (r+1))).powersetCard (j+1) =
      W.powersetCard (j+1) ∪ (W.powersetCard j).image (insert a) := by
    conv_lhs => rw [← insert_erase (mem_univ a)]
    exact powersetCard_succ_insert hWa j
  have hdis : Disjoint (W.powersetCard (j+1)) ((W.powersetCard j).image (insert a)) := by
    apply disjoint_left.mpr
    intro s hs hs'
    obtain ⟨t,_,rfl⟩ := mem_image.mp hs'
    exact not_mem_of_away a hs (mem_insert_self _ _)
  have hins : Set.InjOn (fun s : Finset (Fin (r+1)) => insert a s)
      (↑(W.powersetCard j) : Set (Finset (Fin (r+1)))) := by
    intro s hs t ht h
    have he := congrArg (fun u : Finset (Fin (r+1)) => u.erase a) h
    rwa [erase_insert (not_mem_of_away a hs), erase_insert (not_mem_of_away a ht)] at he
  have he (s : Finset (Fin (r+1))) (σ : Equiv.Perm s) :
      Equiv.Perm.sign σ • (monomial (idx (MinorTerm.mk s σ).edges) 1 :
        MvPolynomial (Fin (r+1) × Fin (r+1)) ℂ) = minorMonomial ⟨s,σ⟩ :=
    (minorMonomial_eq ⟨s,σ⟩).symm
  simp_rw [principalMinorSum_entries, he]
  rw [hsplit, sum_union hdis, sum_image hins]
  simp only [awayMinors, movingMinors, W, mul_sum]
  congr 1
  rw [← sum_add_distrib]
  exact sum_congr rfl fun s hs => by simpa only [mul_sum] using inserted_minors a s (not_mem_of_away a hs)

theorem principalMinorSum_zero_away (r : ℕ) (a : Fin (r+1)) :
    DirectionMoments.principalMinorSum (Matrix.mvPolynomialX (Fin (r+1)) (Fin (r+1)) ℂ) 0 =
      awayMinors a 0 := by
  rw [principalMinorSum_entries]
  simp only [awayMinors, powersetCard_zero]
  exact sum_congr rfl fun s _ => sum_congr rfl fun σ _ => (minorMonomial_eq ⟨s,σ⟩).symm

/-- `w j` includes the sign of the jth minor term. -/
def combinedMinors (r : ℕ) (a : Fin (r+1)) (w : ℕ → ℂ) : MvPolynomial (Fin (r+1) × Fin (r+1)) ℂ :=
  ∑ j ∈ range (r+1), C (w j) * X (a,a)^(r-j) *
    DirectionMoments.principalMinorSum (Matrix.mvPolynomialX (Fin (r+1)) (Fin (r+1)) ℂ) j

theorem combinedMinors_split (r : ℕ) (a : Fin (r+1)) (w : ℕ → ℂ) (hw : w (r+1) = 0) :
    combinedMinors r a w =
      (∑ j ∈ range (r+1), C (w j + w (j+1)) * X (a,a)^(r-j) * awayMinors a j) +
      ∑ j ∈ range r, C (w (j+1)) * X (a,a)^(r-(j+1)) * movingMinors a j := by
  let z : MvPolynomial (Fin (r+1) × Fin (r+1)) ℂ := X (a,a)
  let A (j : ℕ) := C (w j) * z^(r-j) * awayMinors a j
  let B (j : ℕ) := C (w (j+1)) * z^(r-j) * awayMinors a j
  let M (j : ℕ) := C (w (j+1)) * z^(r-(j+1)) * movingMinors a j
  let e (j : ℕ) := DirectionMoments.principalMinorSum (Matrix.mvPolynomialX (Fin (r+1)) (Fin (r+1)) ℂ) j
  let f (j : ℕ) := C (w j) * z^(r-j) * e j
  have he0 : f 0 = A 0 := by simp only [f, A, e, principalMinorSum_zero_away r a]
  have hterm (j : ℕ) (hj : j ∈ range r) : f (j+1) = A (j+1) + B j + M j := by
    have hh := mem_range.mp hj
    have hpow : z^(r-(j+1)) * z = z^(r-j) := by
      rw [← pow_succ, show r-(j+1)+1 = r-j by omega]
    simp only [f, e, principalMinorSum_split r j a, ← show z = X (a,a) from rfl,
      A, B, M, mul_add]
    rw [← hpow]
    ring
  have hsplit : combinedMinors r a w =
      (∑ j ∈ range (r+1), A j) + (∑ j ∈ range r, B j) + ∑ j ∈ range r, M j := by
    change (∑ j ∈ range (r+1), f j) = _
    rw [sum_range_succ' f, sum_range_succ' A, he0, sum_congr rfl hterm]
    simp only [sum_add_distrib]
    abel
  have hlast : (∑ j ∈ range (r+1), B j) = ∑ j ∈ range r, B j := by
    rw [sum_range_succ B, show B r = 0 by simp [B, hw], add_zero]
  rw [hsplit, ← hlast, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun j _ => by simp only [A, B, z, map_add, add_mul]

end TotalProduct.Fock

#print axioms TotalProduct.Fock.fixed_minor_monomial
#print axioms TotalProduct.Fock.principalMinorSum_split
#print axioms TotalProduct.Fock.combinedMinors_split
