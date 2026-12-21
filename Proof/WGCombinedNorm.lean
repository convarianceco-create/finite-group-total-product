module

public import Proof.WGCombinedMinors

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Exact factorial norm of the two disjoint families after pivot cancellation. -/

noncomputable section
open Finset MvPolynomial

namespace TotalProduct.Fock

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev AwayRows (a : I) (j : ℕ) := ↑(((univ : Finset I).erase a).powersetCard j)
private abbrev Away (a : I) (j : ℕ) := Σ s : AwayRows a j, Equiv.Perm s.val
private abbrev Moving (a : I) (j : ℕ) := Σ s : AwayRows a j,
  {σ : Equiv.Perm (insert a s.val : Finset I) // σ (MinorTerm.pivot a s.val) ≠ MinorTerm.pivot a s.val}
private abbrev Terms (a : I) (r : ℕ) := (Σ j : Fin (r+1), Away a j.val) ⊕ (Σ j : Fin r, Moving a j.val)

private theorem away_card {a : I} {j : ℕ} (s : AwayRows a j) : s.val.card = j :=
  (mem_powersetCard.mp s.property).2

private theorem away_not_mem {a : I} {j : ℕ} (s : AwayRows a j) : a ∉ s.val :=
  fun h => (notMem_erase a _) ((mem_powersetCard.mp s.property).1 h)

private def underlying {a : I} {r : ℕ} : Terms a r → MinorTerm I
  | .inl ⟨_, s, σ⟩ => ⟨s.val,σ⟩
  | .inr ⟨_, s, σ⟩ => ⟨insert a s.val,σ.val⟩

private theorem avoids_pivot {a : I} {r : ℕ} (u : Terms a r) : (a,a) ∉ (underlying u).edges := by
  cases u with
  | inl v =>
    rintro h
    exact away_not_mem v.2.1 (by
      change a ∈ (underlying (.inl v : Terms a r)).rows
      rw [← MinorTerm.rows_of_edges]
      exact mem_image_of_mem Prod.fst h)
  | inr v =>
    obtain ⟨j,s,σ⟩ := v
    rintro h
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    have h1 : i = MinorTerm.pivot a s.val := Subtype.ext (congrArg Prod.fst hi)
    have h2 : σ.val i = MinorTerm.pivot a s.val := Subtype.ext (congrArg Prod.snd hi)
    exact σ.property (h1 ▸ h2)

private theorem underlying_injective (a : I) (r : ℕ) : Function.Injective (underlying (a := a) (r := r)) := by
  rintro (⟨j,s,σ⟩ | ⟨j,s,σ⟩) (⟨k,t,τ⟩ | ⟨k,t,τ⟩) h
  · have hst : s.val = t.val := congrArg MinorTerm.rows h
    have hjk : j = k := Fin.ext ((away_card s).symm.trans ((congrArg Finset.card hst).trans (away_card t)))
    subst k
    have he : s = t := Subtype.ext hst
    subst t
    have hστ : σ = τ := eq_of_heq (MinorTerm.mk.inj h).2
    subst τ
    rfl
  · have hs : s.val = insert a t.val := congrArg MinorTerm.rows h
    exact (away_not_mem s (hs ▸ mem_insert_self a t.val)).elim
  · have ht : insert a s.val = t.val := congrArg MinorTerm.rows h
    exact (away_not_mem t (ht ▸ mem_insert_self a s.val)).elim
  · have he : insert a s.val = insert a t.val := congrArg MinorTerm.rows h
    have hst := congrArg (fun S : Finset I => S.erase a) he
    rw [erase_insert (away_not_mem s), erase_insert (away_not_mem t)] at hst
    have hjk : j = k := Fin.ext ((away_card s).symm.trans ((congrArg Finset.card hst).trans (away_card t)))
    subst k
    have hst' : s = t := Subtype.ext hst
    subst t
    have hστ : σ = τ := Subtype.ext (eq_of_heq (MinorTerm.mk.inj h).2)
    subst τ
    rfl

private def shift {a : I} {r : ℕ} : Terms a r → ℕ
  | .inl ⟨j,_,_⟩ => r-j.val
  | .inr ⟨j,_,_⟩ => r-(j.val+1)

private def termCoeff {a : I} {r : ℕ} (w : ℕ → ℂ) (u : Terms a r) : ℂ :=
  (match u with
    | .inl ⟨j,_,_⟩ => w j.val + w (j.val+1)
    | .inr ⟨j,_,_⟩ => w (j.val+1)) * minorSign (underlying u)

omit [Fintype I] in
private theorem norm_minorSign (T : MinorTerm I) : ‖minorSign T‖ = 1 := by
  unfold minorSign
  rcases Int.units_eq_one_or (Equiv.Perm.sign T.perm) with h | h <;> simp [h]

private def assembled (a : I) (r : ℕ) (w : ℕ → ℂ) : MvPolynomial (I × I) ℂ :=
  ∑ u : Terms a r, monomial (idx (underlying u).edges + Finsupp.single (a,a) (shift u)) (termCoeff w u)

set_option maxHeartbeats 1000000 in
private theorem assembled_norm (a : I) (r : ℕ) (w : ℕ → ℂ) :
    factorialNormSq (assembled a r w) = ∑ u : Terms a r, ((shift u).factorial : ℝ) * ‖termCoeff w u‖^2 := by
  unfold assembled
  have he : Function.Injective (fun u : Terms a r => idx (underlying u).edges + Finsupp.single (a,a) (shift u)) := by
    intro x y h
    have hk := DFunLike.congr_fun h (a,a)
    simp only [Finsupp.add_apply, idx_apply, ite_eq_right (avoids_pivot x), ite_eq_right (avoids_pivot y),
      Finsupp.single_eq_same, zero_add] at hk
    change shift x = shift y at hk
    change idx (underlying x).edges + Finsupp.single (a,a) (shift x) =
      idx (underlying y).edges + Finsupp.single (a,a) (shift y) at h
    rw [hk] at h
    have he := congrArg Finsupp.support (add_right_cancel h)
    rw [idx_support, idx_support] at he
    exact underlying_injective a r (MinorTerm.edges_injective he)
  rw [factorialNormSq_monomial_sum (univ : Finset (Terms a r))
    (fun u => idx (underlying u).edges + Finsupp.single (a,a) (shift u)) (termCoeff w) he.injOn]
  refine sum_congr rfl fun u _ => ?_
  rw [MinorTerm.shifted_factorial (a,a) (underlying u) (avoids_pivot u)]

private theorem moving_count (a : I) {j : ℕ} (s : AwayRows a j) :
    Fintype.card {σ : Equiv.Perm (insert a s.val : Finset I) // σ (MinorTerm.pivot a s.val) ≠ MinorTerm.pivot a s.val} =
      j*j.factorial := by
  rw [card_permutations_moving, Fintype.card_coe, card_insert_of_notMem (away_not_mem s), away_card s,
    Nat.add_sub_cancel, Nat.factorial_succ, Nat.succ_mul, Nat.add_sub_cancel]

private theorem away_count (a : I) (r j : ℕ) (ha : Fintype.card I = r+1) :
    Fintype.card (AwayRows a j) = r.choose j := by
  rw [Fintype.card_coe, card_powersetCard, card_erase_of_mem (mem_univ a), card_univ, ha, Nat.add_sub_cancel]

private theorem count_factor (r j : ℕ) (hj : j ≤ r) :
    (r.choose j : ℝ) * j.factorial * (r-j).factorial = r.factorial := by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj

private theorem assembled_norm_eval (a : I) (r : ℕ) (w : ℕ → ℂ) (ha : Fintype.card I = r+1) :
    factorialNormSq (assembled a r w) =
      (r.factorial : ℝ) * ((∑ j : Fin (r+1), ‖w j.val + w (j.val+1)‖^2) +
        ∑ j : Fin r, ((j.val : ℝ) / ((r-j.val : ℕ) : ℝ)) * ‖w (j.val+1)‖^2) := by
  rw [assembled_norm, Fintype.sum_sum_type, mul_add]
  simp only [Fintype.sum_sigma, shift, termCoeff, norm_mul, norm_minorSign, mul_one]
  conv_rhs => rw [mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_perm, Fintype.card_coe, away_card, away_count a r j.val ha]
    have h := count_factor r j.val (Nat.le_of_lt_succ j.isLt)
    linear_combination ‖w j.val + w (j.val+1)‖^2 * h
  · refine sum_congr rfl fun j _ => ?_
    simp only [sum_const, nsmul_eq_mul, card_univ, moving_count, Nat.cast_mul, away_count a r j.val ha]
    have ht : ((r-(j.val+1)).factorial : ℝ) * ((r-j.val : ℕ) : ℝ) = (r-j.val).factorial := by
      have e : r-j.val = r-(j.val+1)+1 := by omega
      conv_rhs => rw [e, Nat.factorial_succ, ← e, Nat.cast_mul, mul_comm]
    have hn : ((r-j.val : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt j.isLt).ne'
    have hh : (r.choose j.val : ℝ) * j.val.factorial * (r-(j.val+1)).factorial =
        (r.factorial : ℝ) / ((r-j.val : ℕ) : ℝ) := by
      apply (eq_div_iff hn).mpr
      rw [mul_assoc, ht]
      exact count_factor r j.val j.isLt.le
    calc
      _ = ((r.choose j.val : ℝ) * j.val.factorial * (r-(j.val+1)).factorial) *
          ((j.val : ℝ) * ‖w (j.val+1)‖^2) := by ring
      _ = _ := by rw [hh]; ring

omit [Fintype I] in
private theorem scaled_minor (a : I) (T : MinorTerm I) (k : ℕ) (c : ℂ) :
    C c * X (a,a)^k * minorMonomial T =
      monomial (idx T.edges + Finsupp.single (a,a) k) (c * minorSign T) := by
  rw [minorMonomial, mul_assoc, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
    C_mul_monomial, add_comm (Finsupp.single (a,a) k)]

private theorem assembled_as_sums (a : I) (r : ℕ) (w : ℕ → ℂ) :
    assembled a r w =
      (∑ j ∈ range (r+1), C (w j + w (j+1)) * X (a,a)^(r-j) * awayMinors a j) +
      ∑ j ∈ range r, C (w (j+1)) * X (a,a)^(r-(j+1)) * movingMinors a j := by
  have hA (j : Fin (r+1)) :
      (∑ s : AwayRows a j.val, ∑ σ : Equiv.Perm s.val,
        monomial (idx (MinorTerm.mk s.val σ).edges + Finsupp.single (a,a) (r-j.val))
          ((w j.val + w (j.val+1)) * minorSign ⟨s.val,σ⟩)) =
      C (w j.val + w (j.val+1)) * X (a,a)^(r-j.val) * awayMinors a j.val := by
    simp only [awayMinors, mul_sum, scaled_minor]
    rw [← sum_attach (s := ((univ : Finset I).erase a).powersetCard j.val)]
    rfl
  have hM (j : Fin r) :
      (∑ s : AwayRows a j.val, ∑ σ : {σ : Equiv.Perm (insert a s.val : Finset I) //
        σ (MinorTerm.pivot a s.val) ≠ MinorTerm.pivot a s.val},
        monomial (idx (MinorTerm.mk (insert a s.val) σ.val).edges + Finsupp.single (a,a) (r-(j.val+1)))
          (w (j.val+1) * minorSign ⟨insert a s.val,σ.val⟩)) =
      C (w (j.val+1)) * X (a,a)^(r-(j.val+1)) * movingMinors a j.val := by
    simp only [movingMinors, mul_sum, scaled_minor]
    rw [← sum_attach (s := ((univ : Finset I).erase a).powersetCard j.val)]
    rfl
  simp only [assembled, Fintype.sum_sum_type, Fintype.sum_sigma, underlying, shift, termCoeff]
  rw [sum_congr rfl (fun j _ => hA j), sum_congr rfl (fun j _ => hM j)]
  congr 1
  · exact Fin.sum_univ_eq_sum_range (fun j => C (w j + w (j+1)) * X (a,a)^(r-j) * awayMinors a j) (r+1)
  · exact Fin.sum_univ_eq_sum_range (fun j => C (w (j+1)) * X (a,a)^(r-(j+1)) * movingMinors a j) r

/-- The exact squared norm. The moving-pivot term has denominator `r-j`
when indexed by its `j` other rows. -/
theorem combinedMinors_normSq (r : ℕ) (a : Fin (r+1)) (w : ℕ → ℂ) (hw : w (r+1) = 0) :
    factorialNormSq (combinedMinors r a w) =
      (r.factorial : ℝ) * ((∑ j : Fin (r+1), ‖w j.val + w (j.val+1)‖^2) +
        ∑ j : Fin r, ((j.val : ℝ) / ((r-j.val : ℕ) : ℝ)) * ‖w (j.val+1)‖^2) := by
  rw [combinedMinors_split r a w hw, ← assembled_as_sums a r w]
  exact assembled_norm_eval a r w (Fintype.card_fin _)

/-- The paper uses the larger weight `j` in the moving-pivot sum. -/
theorem combinedMinors_normSq_le (r : ℕ) (a : Fin (r+1)) (w : ℕ → ℂ) (hw : w (r+1) = 0) :
    factorialNormSq (combinedMinors r a w) ≤
      (r.factorial : ℝ) * ((∑ j : Fin (r+1), ‖w j.val + w (j.val+1)‖^2) +
        ∑ j : Fin r, (j.val : ℝ) * ‖w (j.val+1)‖^2) := by
  rw [combinedMinors_normSq r a w hw]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_right
  apply sum_le_sum
  intro j _
  have h : (1 : ℝ) ≤ ((r-j.val : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt j.isLt
  exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) h) (sq_nonneg _)

end TotalProduct.Fock

#print axioms TotalProduct.Fock.combinedMinors_normSq
#print axioms TotalProduct.Fock.combinedMinors_normSq_le
