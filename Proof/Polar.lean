module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
Polarization for ordered products in matrix semirings.
The coefficient ring R is commutative. No two letter matrices need commute.
-/

noncomputable section
namespace Polar

open MvPolynomial

variable {G : Type*} [Fintype G]

/-- A noncommutative expansion. Positions are ordered from 0 to n-1. -/
theorem words {S : Type*} [Semiring S] (F : G → S) (n : ℕ) :
    (∑ g, F g) ^ n = ∑ w : Fin n → G, (List.ofFn (fun i => F (w i))).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, ← (Fin.consEquiv (fun _ : Fin (n+1) => G)).sum_comp,
      Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    change F g * _ = (List.ofFn (fun i => F (Fin.cons (α := fun _ : Fin (n+1) => G) g w i))).prod
    simp only [List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ]

/-- The squarefree multi-index with every exponent one. -/
def full (G : Type*) [Fintype G] : G →₀ ℕ := ∑ g : G, Finsupp.single g 1

/-- Multiplicities of a word. -/
def multi {n : ℕ} (w : Fin n → G) : G →₀ ℕ := ∑ i, Finsupp.single (w i) 1

theorem multi_of_equiv (e : Fin (Fintype.card G) ≃ G) :
    multi e = full G :=
  e.sum_comp (fun g => Finsupp.single g 1)

theorem bijective_of_multi {w : Fin (Fintype.card G) → G} (hw : multi w = full G) :
    Function.Bijective w := by
  classical
  refine (Fintype.bijective_iff_surjective_and_card w).mpr ⟨?_, Fintype.card_fin _⟩
  intro g
  by_contra hg
  have h0 : ∀ i, w i ≠ g := fun i h => hg ⟨i, h⟩
  have h1 := DFunLike.congr_fun hw g
  simp [multi, full, Finsupp.finsetSum_apply, Finsupp.single_apply, h0] at h1

variable [DecidableEq G]

/-- Only permutations survive squarefree coefficient extraction. -/
theorem retain_equiv {S : Type*} [AddCommMonoid S]
    (F : (Fin (Fintype.card G) → G) → S) :
    (∑ w, if multi w = full G then F w else 0)
      = ∑ e : Fin (Fintype.card G) ≃ G, F e := by
  symm
  apply Fintype.sum_of_injective (fun e : Fin (Fintype.card G) ≃ G => ⇑e)
    (fun a b h => Equiv.ext (congrFun h))
  · intro w hw
    exact ite_eq_right fun hh => hw ⟨Equiv.ofBijective w (bijective_of_multi hh), rfl⟩
  · intro e
    exact (ite_eq_left (multi_of_equiv e)).symm

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]

/-- A matrix with commuting variables and arbitrary letter matrices. -/
def pencil (A : G → Matrix ι ι R) : Matrix ι ι (MvPolynomial G R) :=
  ∑ g, (X g : MvPolynomial G R) • (C : R →+* MvPolynomial G R).mapMatrix (A g)

omit [Fintype G] [DecidableEq G] in
theorem matrix_word (A : G → Matrix ι ι R) {n : ℕ} (w : Fin n → G) :
    (List.ofFn (fun i => (X (w i) : MvPolynomial G R) • (C : R →+* MvPolynomial G R).mapMatrix (A (w i)))).prod
       = monomial (multi w) (1:R) • (C : R →+* MvPolynomial G R).mapMatrix (List.ofFn (fun i => A (w i))).prod := by
  induction n with
  | zero =>
    rw [List.ofFn_zero, List.ofFn_zero, List.prod_nil, List.prod_nil,
      map_one ((C : R →+* MvPolynomial G R).mapMatrix (m := ι))]
    simp [multi]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons,
      ih (fun i => w i.succ), map_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
    have h : multi w = Finsupp.single (w 0) 1 + multi (fun i => w i.succ) :=
      Fin.sum_univ_succ _
    rw [h]
    simp only [X, monomial_mul_monomial, one_mul]

omit [Fintype G] [DecidableEq G] in
theorem trace_word (A : G → Matrix ι ι R) {n : ℕ} (w : Fin n → G) :
    Matrix.trace (List.ofFn (fun i =>
      (X (w i) : MvPolynomial G R) • (C : R →+* MvPolynomial G R).mapMatrix (A (w i)))).prod
       = monomial (multi w) (Matrix.trace (List.ofFn (fun i => A (w i))).prod) := by
  rw [matrix_word A w, Matrix.trace_smul, smul_eq_mul]
  have h (M : Matrix ι ι R) :
      Matrix.trace ((C : R →+* MvPolynomial G R).mapMatrix M) = C (Matrix.trace M) := by
    simp [Matrix.trace, Matrix.diag, map_sum]
  rw [h]
  change _ * monomial 0 _ = _
  rw [monomial_mul_monomial, add_zero, one_mul]

theorem coeff_trace_pow (A : G → Matrix ι ι R) :
    (Matrix.trace (pencil A ^ Fintype.card G)).coeff (full G) =
      ∑ e : Fin (Fintype.card G) ≃ G, Matrix.trace (List.ofFn (fun i => A (e i))).prod := by
  rw [pencil, words, Matrix.trace_sum, coeff_sum]
  simp_rw [trace_word, coeff_monomial]
  exact retain_equiv (fun w => Matrix.trace (List.ofFn (fun i => A (w i))).prod)

theorem coeff_trace_rep [Monoid G] (ρ : G →* Matrix ι ι R) :
    (Matrix.trace (pencil ρ ^ Fintype.card G)).coeff (full G) =
      ∑ e : Fin (Fintype.card G) ≃ G, Matrix.trace (ρ (List.ofFn (fun i => e i)).prod) := by
  rw [coeff_trace_pow]
  simp only [map_list_prod, List.map_ofFn, Function.comp_def]

end Polar
#print axioms Polar.coeff_trace_rep

