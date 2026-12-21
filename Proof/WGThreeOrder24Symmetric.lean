module

public import Proof.WGThreeSymmetricCount
public import Proof.WGThreeSymmetricCharacter

@[expose] public section

/-! Exact coefficient and finite comparison for the faithful order-24 branch. -/
namespace TP144.Rot.Symmetric
open TotalProduct Polar Polar.Three Finset

noncomputable section

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem three_bias_order24_scalar_one (Y : Irrep G) (hd : Y.d = 3) (hn : Fintype.card G = 24)
    (hs : Nat.card Y.scalarSubgroup = 1) :
    Y.bias = (symmetricTraceSum : ℂ) / (3 * (Nat.factorial 24 : ℂ)) := by
  obtain ⟨e⟩ := Y.three_order24_symmetric hd hn hs
  obtain ⟨hc,hχ⟩ := symmetric_derived_character Y hd e hs
  let M := model.comp e.toMonoidHom
  have hsur : Function.Surjective e.toMonoidHom := e.surjective
  have hcomm := (map_commutator_of_surjective hsur).trans commutator_perm_four
  have htrace (a : Ordering G) : Matrix.trace (M (outcome a)) = Y.χ (outcome a) := by
    have he : Even (Nat.card (commutator G)) := hc ▸ (by decide : Even 12)
    have hg := (allowed_even he _).mp (outcome_allowed a)
    have hA : e (outcome a) ∈ alternatingGroup (Fin 4) := hcomm ▸ Subgroup.mem_map_of_mem e.toMonoidHom hg
    exact (model_trace_even _ (Equiv.Perm.mem_alternatingGroup.mp hA)).trans (hχ _ hg).symm
  have h := trace_pair M (full G) (Fintype.card G)
  have hfull (g : G) : full G g = 1 := by
    simp [full, Finsupp.finsetSum_apply, Finsupp.single_apply]
  simp only [fact, hfull, Nat.factorial_one, Nat.cast_one, prod_const_one, one_mul, pow_one] at h
  have hp : (∏ g : G, letterForm (M g)) =
      ∏ p : Equiv.Perm (Fin 4), letterForm (model p) :=
    e.toEquiv.prod_comp (fun p => letterForm (model p))
  rw [hp, coeff_trace_rep] at h
  change (∑ a : Ordering G, Matrix.trace (M (outcome a))) =
    pair (Matrix.trace (matrix ^ Fintype.card G)) (∏ p : Equiv.Perm (Fin 4), letterForm (model p)) at h
  simp_rw [htrace] at h
  have hnumer : (∑ a : Ordering G, Y.χ (outcome a)) = (symmetricTraceSum : ℂ) :=
    h.trans (by rw [hn, pair_symmetric])
  rw [Irrep.bias, hd, hnumer, hn, div_div]
  norm_num

end

def SymmetricIntegerCheck : Prop :=
    3^9 * symmetricTraceSum.natAbs < 3 * (Nat.factorial 24)

theorem symmetric_check_of_value {v : ℤ} (h : symmetricTraceSum = v)
    (hc : 3^9 * v.natAbs < 3 * (Nat.factorial 24)) : SymmetricIntegerCheck :=
  (congrArg (fun t : ℤ => 3^9 * t.natAbs < 3 * (Nat.factorial 24)) h).mpr hc

noncomputable section

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem three_load_order24_scalar_one_of_check (Y : Irrep G) (hd : Y.d = 3)
    (hn : Fintype.card G = 24) (hs : Nat.card Y.scalarSubgroup = 1) (hc : SymmetricIntegerCheck) :
    load Y < 1 := by
  have hnumer : ‖Y.bias‖ = (symmetricTraceSum.natAbs : ℝ) / (3 * (Nat.factorial 24 : ℝ)) := by
    rw [three_bias_order24_scalar_one Y hd hn hs, norm_div, norm_mul, Complex.norm_intCast,
      Complex.norm_ofNat, Complex.norm_natCast, Nat.cast_natAbs, Int.cast_abs]
  have hscale : scale 24 = (3 : ℝ)^9 := by
    rw [scale, show ((3 * (24 : ℕ) : ℝ) / 8) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [load, hn, hscale, hnumer, ← mul_div_assoc, div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * (Nat.factorial 24 : ℝ)),
    one_mul]
  unfold SymmetricIntegerCheck at hc
  exact_mod_cast hc

theorem three_load_order24_of_check (Y : Irrep G) (hd : Y.d = 3) (hn : Fintype.card G = 24)
    (hc : SymmetricIntegerCheck) : load Y < 1 := by
  rcases Y.projective_card_three_small hd (Or.inr (Or.inr hn)) with h | h
  · exact three_load_order24_scalar_one_of_check Y hd hn h.1 hc
  · exact (three_load_order24_scalar_two Y hd hn h.2.1).trans (by norm_num)

end

end TP144.Rot.Symmetric

#print axioms TP144.Rot.Symmetric.three_bias_order24_scalar_one
#print axioms TP144.Rot.Symmetric.three_load_order24_of_check
