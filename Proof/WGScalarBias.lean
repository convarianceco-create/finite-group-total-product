module

public import Proof.Fourier
public import Proof.WGPolynomial

@[expose] public section

/-! Deleting scalar letters from the actual ordering bias. -/

noncomputable section
open Finset MvPolynomial

namespace TotalProduct.Fock

variable {G I : Type*} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]

private theorem trace_coeff_zero_of_letter (A : G → Matrix I I ℂ) {g : G} (hA : A g = 0)
    {S : Finset G} (hg : g ∈ S) (k : ℕ) :
    (Matrix.trace (Polar.pencil A ^ k)).coeff (idx S) = 0 := by
  rw [Polar.pencil, Polar.words, Matrix.trace_sum, coeff_sum]
  apply sum_eq_zero
  intro w _
  rw [Polar.trace_word, coeff_monomial]
  split
  · rename_i h
    have hit : ∃ i, w i = g := by
      by_contra! hh
      have h' := DFunLike.congr_fun h g
      simp [Polar.multi, Finsupp.finsetSum_apply, hh, idx_apply, hg] at h'
    obtain ⟨i, hi⟩ := hit
    have hm : (0 : Matrix I I ℂ) ∈ List.ofFn (fun i => A (w i)) :=
      List.mem_ofFn.mpr ⟨i, hi ▸ hA⟩
    rw [List.prod_eq_zero hm, Matrix.trace_zero]
  · rfl

/-- A mask changes none of the coefficients whose support avoids the masked letters. -/
theorem trace_coeff_mask (A : G → Matrix I I ℂ) (F S : Finset G) (hS : Disjoint F S) (k : ℕ) :
    (Matrix.trace (Polar.pencil (fun g => if g ∈ F then 0 else A g) ^ k)).coeff (idx S) =
      (Matrix.trace (Polar.pencil A ^ k)).coeff (idx S) := by
  simp only [Polar.pencil, Polar.words, Matrix.trace_sum, coeff_sum]
  apply sum_congr rfl
  intro w _
  rw [Polar.trace_word (fun g => if g ∈ F then 0 else A g) w, Polar.trace_word A w,
    coeff_monomial, coeff_monomial]
  split
  · rename_i h
    have hw (i : Fin k) : w i ∈ S := by
      by_contra hi
      have hz : Polar.multi w (w i) = 0 := by
        rw [show Polar.multi w = idx S from h, idx_apply, ite_eq_right hi]
      have hl : (Finsupp.single (w i) 1) (w i) ≤ Polar.multi w (w i) := by
        rw [Polar.multi, Finsupp.finsetSum_apply]
        exact single_le_sum (f := fun j => Finsupp.single (w j) 1 (w i))
          (fun _ _ => Nat.zero_le _) (mem_univ i)
      simp [hz] at hl
    have he : (fun i : Fin k => if w i ∈ F then 0 else A (w i)) = fun i => A (w i) :=
      funext fun i => ite_eq_right (fun hi => (disjoint_left.mp hS) hi (hw i))
    rw [he]
  · rfl

/-- Delete scalar matrices from a coefficient of the full trace power.
The binomial factor counts the positions of the deleted letters. -/
theorem trace_coeff_remove_scalar (A : G → Matrix I I ℂ) (F : Finset G) (z : G → ℂ)
    (hz : ∀ g ∈ F, A g = z g • (1 : Matrix I I ℂ)) :
    let n := Fintype.card G
    let m := Fᶜ.card
    (Matrix.trace (Polar.pencil A ^ n)).coeff (Polar.full G) =
      ((n.choose F.card : ℂ) * F.card.factorial * ∏ g ∈ F, z g) *
        (Matrix.trace (Polar.pencil A ^ m)).coeff (idx Fᶜ) := by
  intro n m
  let A' : G → Matrix I I ℂ := fun g => if g ∈ F then 0 else A g
  let w : G → ℂ := fun g => if g ∈ F then z g else 0
  let a : MvPolynomial G ℂ := ∑ g, w g • X g
  have hsplit : Polar.pencil A = a • (1 : Matrix I I (MvPolynomial G ℂ)) + Polar.pencil A' := by
    ext i j : 1
    simp only [Polar.pencil, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      RingHom.mapMatrix_apply, Matrix.map_apply, a, sum_mul, smul_eq_C_mul]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro g _
    by_cases hg : g ∈ F
    · by_cases hij : i = j <;> simp [hz g hg, w, A', hg, Matrix.one_apply, hij, mul_comm]
    · simp [w, A', hg]
  have hc : Commute (a • (1 : Matrix I I (MvPolynomial G ℂ))) (Polar.pencil A') := by
    rw [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  nth_rw 1 [hsplit]
  rw [hc.add_pow, Matrix.trace_sum, coeff_sum, ← show idx (univ : Finset G) = Polar.full G from rfl]
  have hterm (k : ℕ) :
      (Matrix.trace ((a • (1 : Matrix I I (MvPolynomial G ℂ))) ^ k *
        Polar.pencil A' ^ (n-k) * (n.choose k : Matrix I I (MvPolynomial G ℂ)))).coeff (idx univ) =
      if k = F.card then ((n.choose k : ℂ) * k.factorial * ∏ g ∈ F, z g) *
        (Matrix.trace (Polar.pencil A ^ (n-k))).coeff (idx Fᶜ) else 0 := by
    rw [smul_pow, one_pow, smul_mul_assoc, one_mul]
    -- Move the natural scalar through trace and extract the two disjoint supports.
    simp only [← nsmul_eq_mul', Matrix.trace_smul, smul_eq_mul, coeff_smul]
    rw [coeff_bipartition, sum_eq_single F]
    · rw [coeff_linear, show (univ : Finset G) \ F = Fᶜ from rfl,
        trace_coeff_mask A F Fᶜ disjoint_compl_right]
      have hw : ∏ g ∈ F, w g = ∏ g ∈ F, z g := prod_congr rfl fun g hg => ite_eq_left hg
      by_cases hk : k = F.card
      · simp [hk, hw]; ring
      · simp [hk, Ne.symm]
    · intro J _ hJF
      by_cases hsub : J ⊆ F
      · obtain ⟨g, hgF, hgJ⟩ := not_subset.mp (fun hh => hJF (Subset.antisymm hsub hh))
        rw [trace_coeff_zero_of_letter A' (g := g) (by simp [A', hgF]) (by simp [hgJ]), mul_zero]
      · obtain ⟨g, hgJ, hgF⟩ := not_subset.mp hsub
        rw [coeff_linear, prod_eq_zero hgJ (by simp [w, hgF])]
        split <;> simp
    · intro hF
      exact (hF (mem_powerset.mpr (subset_univ F))).elim
  simp_rw [hterm]
  rw [sum_eq_single F.card]
  · simp [m, n, card_compl]
  · intro k _ hk
    exact ite_eq_right hk
  · simp [n, Nat.lt_succ_of_le (card_le_univ F)]

end TotalProduct.Fock

namespace TotalProduct.Irrep

variable {G I : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]

/-- The norm of the true bias equals the factorial-normalized squarefree
trace coefficient after discarding any specified set of scalar letters. -/
theorem norm_bias_remove_scalar (X : Irrep G) (b : Module.Basis I ℂ X.V)
    (F : Finset G) (hf : ∀ g ∈ F, ∃ z : ℂ, X.ρ g = z • (1 : Module.End ℂ X.V)) :
    ‖X.bias‖ = ‖(Matrix.trace (groupPencil X.ρ b ^ Fᶜ.card)).coeff (Fock.idx Fᶜ)‖ /
      ((X.d : ℝ) * Fᶜ.card.factorial) := by
  classical
  let z : G → ℂ := fun g => if h : g ∈ F then (hf g h).choose else 0
  have hz (g) (hg : g ∈ F) : X.ρ g = z g • (1 : Module.End ℂ X.V) := by
    simpa only [z, dite_eq_left hg] using (hf g hg).choose_spec
  have hu (g) (hg : g ∈ F) : ‖z g‖ = 1 := by
    obtain ⟨u, hu⟩ := exists_ne (0 : X.V)
    have he : X.overlap u g = z g := by
      simp [overlap, hz g hg, X.cov_self u hu]
    rw [← he]
    exact X.scalar_overlap u hu ⟨z g, hz g hg⟩
  rw [bias_coeff X b, groupPencil,
    Fock.trace_coeff_remove_scalar (fun g => LinearMap.toMatrix b b (X.ρ g)) F z
      (fun g hg => by simp [hz g hg]), norm_div, norm_mul,
    norm_mul, norm_prod, prod_eq_one hu, mul_one, norm_mul]
  simp only [norm_mul, Complex.norm_natCast]
  have hfactor : ((Fintype.card G).choose F.card : ℝ) * F.card.factorial * Fᶜ.card.factorial =
      (Fintype.card G).factorial := by
    rw [card_compl]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (card_le_univ F)
  rw [← hfactor]
  have hp : (0 : ℝ) < ((Fintype.card G).choose F.card : ℝ) * F.card.factorial := by
    exact mul_pos (by exact_mod_cast Nat.choose_pos (card_le_univ F)) (by positivity)
  rw [mul_left_comm (X.d : ℝ), mul_div_mul_left _ _ hp.ne']

end TotalProduct.Irrep

#print axioms TotalProduct.Fock.trace_coeff_remove_scalar
#print axioms TotalProduct.Irrep.norm_bias_remove_scalar
