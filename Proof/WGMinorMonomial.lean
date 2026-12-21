module

public import Proof.WGPolynomial
public import Proof.WGTraceGenerating

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! A principal-minor monomial determines its chosen rows and their permutation. -/

noncomputable section
open Finset

namespace TotalProduct.Fock

variable {I : Type*} [DecidableEq I]

structure MinorTerm (I : Type*) where
  rows : Finset I
  perm : Equiv.Perm rows

namespace MinorTerm

def edges (T : MinorTerm I) : Finset (I × I) :=
  univ.image (fun i : T.rows => (i.val, (T.perm i).val))

theorem card_edges (T : MinorTerm I) : T.edges.card = T.rows.card := by
  rw [edges, card_image_of_injective univ (fun _ _ h => Subtype.ext (congrArg Prod.fst h)),
    card_univ, Fintype.card_coe]

theorem rows_of_edges (T : MinorTerm I) : T.edges.image Prod.fst = T.rows := by
  ext i
  constructor
  · intro hi
    obtain ⟨ij, hij, rfl⟩ := mem_image.mp hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hij
    exact j.2
  · intro hi
    exact mem_image.mpr ⟨(i, (T.perm ⟨i,hi⟩).val), mem_image_of_mem _ (mem_univ (⟨i,hi⟩ : T.rows)), rfl⟩

theorem edges_injective : Function.Injective (edges : MinorTerm I → Finset (I × I)) := by
  rintro ⟨S, σ⟩ ⟨T, τ⟩ h
  have hr := congrArg (fun s : Finset (I × I) => s.image Prod.fst) h
  rw [rows_of_edges, rows_of_edges] at hr
  change S = T at hr
  subst T
  congr 1
  apply Equiv.ext
  intro i
  have hmem : (i.val, (σ i).val) ∈ (MinorTerm.mk S σ).edges := mem_image_of_mem _ (mem_univ i)
  rw [h] at hmem
  obtain ⟨j, _, hj⟩ := mem_image.mp hmem
  have he : j = i := Subtype.ext (congrArg Prod.fst hj)
  subst j
  exact Subtype.ext (congrArg Prod.snd hj).symm

/-- Powers of a distinguished entry can be separated from minor terms that avoid it. -/
theorem shifted_injective (a : I × I) :
    Function.Injective (fun T : {T : MinorTerm I // a ∉ T.edges} × ℕ =>
      idx T.1.val.edges + Finsupp.single a T.2) := by
  rintro ⟨⟨T, hT⟩, k⟩ ⟨⟨S, hS⟩, l⟩ h
  have hkl := DFunLike.congr_fun h a
  simp only [Finsupp.add_apply, idx_apply, ite_eq_right hT, ite_eq_right hS,
    Finsupp.single_eq_same, zero_add] at hkl
  subst l
  have he := congrArg Finsupp.support (add_right_cancel h)
  rw [idx_support, idx_support] at he
  exact Prod.ext (Subtype.ext (edges_injective he)) rfl

private theorem vars_of_edges (T : MinorTerm I) :
    (∏ i : T.rows, MvPolynomial.X (i.val, (T.perm i).val) : MvPolynomial (I × I) ℂ) =
      MvPolynomial.monomial (idx T.edges) 1 := by
  have h (S : Finset (I × I)) :
      (∏ ij ∈ S, MvPolynomial.X ij : MvPolynomial (I × I) ℂ) = MvPolynomial.monomial (idx S) 1 := by
    induction S using Finset.induction_on with
    | empty => simp [idx]
    | @insert ij S hi ih =>
      have he : idx (insert ij S) = Finsupp.single ij 1 + idx S := by simp [idx, sum_insert hi]
      rw [prod_insert hi, ih, he, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [← h T.edges, edges, prod_image (fun i _ j _ he => Subtype.ext (congrArg Prod.fst he))]

end MinorTerm

/-- The principal-minor sum in independent entries, indexed by its partial permutations. -/
theorem principalMinorSum_entries (d j : ℕ) :
    DirectionMoments.principalMinorSum (Matrix.mvPolynomialX (Fin (d+1)) (Fin (d+1)) ℂ) j =
      ∑ s ∈ (univ : Finset (Fin (d+1))).powersetCard j, ∑ σ : Equiv.Perm s,
        Equiv.Perm.sign σ • MvPolynomial.monomial (idx (MinorTerm.mk s σ).edges) 1 := by
  unfold DirectionMoments.principalMinorSum
  apply sum_congr rfl
  intro s _
  rw [← Matrix.det_transpose, Matrix.det_apply]
  apply sum_congr rfl
  intro σ _
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.mvPolynomialX_apply]
  rw [MinorTerm.vars_of_edges (MinorTerm.mk s σ)]

private def permTargetEquiv (a : I) : I × {σ : Equiv.Perm I // σ a = a} ≃ Equiv.Perm I where
  toFun z := Equiv.swap a z.1 * z.2.val
  invFun σ := (σ a, ⟨Equiv.swap a (σ a) * σ, by simp⟩)
  left_inv z := by
    obtain ⟨i, ⟨σ, hσ⟩⟩ := z
    have h : (Equiv.swap a i * σ) a = i := by simp [hσ]
    refine Prod.ext h (Subtype.ext ?_)
    change Equiv.swap a ((Equiv.swap a i * σ) a) * (Equiv.swap a i * σ) = σ
    rw [h, Equiv.swap_mul_self_mul]
  right_inv σ := by simp [Equiv.swap_mul_self_mul]

theorem card_permutations_fixing [Fintype I] (a : I) :
    Fintype.card {σ : Equiv.Perm I // σ a = a} = (Fintype.card I - 1).factorial := by
  have h := Fintype.card_congr (permTargetEquiv a)
  rw [Fintype.card_prod, Fintype.card_perm] at h
  let n := Fintype.card I
  have hp : 0 < n := Fintype.card_pos_iff.mpr ⟨a⟩
  have hfac : n.factorial = n * (n-1).factorial := by
    nth_rw 1 [← Nat.sub_add_cancel (show 1 ≤ n from hp)]
    rw [Nat.factorial_succ, Nat.sub_add_cancel (show 1 ≤ n from hp)]
  exact Nat.eq_of_mul_eq_mul_left hp (h.trans hfac)

theorem card_permutations_moving [Fintype I] (a : I) :
    Fintype.card {σ : Equiv.Perm I // σ a ≠ a} = (Fintype.card I).factorial - (Fintype.card I - 1).factorial := by
  rw [Fintype.card_subtype_compl, Fintype.card_perm, card_permutations_fixing]

end TotalProduct.Fock

#print axioms TotalProduct.Fock.MinorTerm.shifted_injective
#print axioms TotalProduct.Fock.principalMinorSum_entries
#print axioms TotalProduct.Fock.card_permutations_moving
