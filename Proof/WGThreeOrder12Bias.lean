module

public import Proof.WGThreeSmallRotation
public import Proof.WGThreeOrder12

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The ordinary order-12 estimate for the actual three-dimensional bias. -/
noncomputable section
open Finset
open TotalProduct

namespace TP144.Rot

private abbrev identitySymbol : Symbol := ((false, false), 0)

private def signPerm : Bool × Bool → Equiv.Perm (Fin 4)
  | (false, false) => 1
  | (false, true) => Equiv.swap 0 1 * Equiv.swap 2 3
  | (true, false) => Equiv.swap 0 2 * Equiv.swap 1 3
  | (true, true) => Equiv.swap 0 3 * Equiv.swap 1 2

private def labelPerm (s : Symbol) : Equiv.Perm (Fin 4) :=
  signPerm s.1 * (Equiv.swap 1 2 * Equiv.swap 2 3) ^ s.2.val

private def symbolMul (s t : Symbol) : Symbol :=
  toSym ((rep s).1 * turn s.2 (rep t).1, s.2 + t.2)

private theorem labelPerm_mul : ∀ s t, labelPerm (symbolMul s t) = labelPerm s * labelPerm t := by
  decide +kernel

private theorem labelPerm_inj : Function.Injective labelPerm := by
  change ∀ s t : Symbol, labelPerm s = labelPerm t → s = t
  decide +kernel

private theorem labelPerm_even : ∀ s, labelPerm s ∈ alternatingGroup (Fin 4) := by
  simp only [Equiv.Perm.mem_alternatingGroup]
  decide +kernel

private def symbolAlt : Symbol ≃ alternatingGroup (Fin 4) :=
  let f : Symbol → alternatingGroup (Fin 4) := fun s => ⟨labelPerm s, labelPerm_even s⟩
  have hf : Function.Injective f := fun _ _ h => labelPerm_inj (congrArg Subtype.val h)
  have hc : Fintype.card Symbol = Fintype.card (alternatingGroup (Fin 4)) := by
    rw [card_symbol, card_alternatingGroup]
    decide +kernel
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hc⟩)

private theorem symbolAlt_mul (s t : Symbol) :
    symbolAlt (symbolMul s t) = symbolAlt s * symbolAlt t := by
  apply Subtype.ext
  exact labelPerm_mul s t

private theorem symbolAlt_one : symbolAlt identitySymbol = 1 := by
  apply Subtype.ext
  change labelPerm identitySymbol = 1
  decide +kernel

private theorem symbolT_mul (s t : Symbol) :
    T (rep (symbolMul s t)) = T (rep s) * T (rep t) := by
  have hr : ∀ s t : Symbol, ∀ i j : Fin 3,
      rotEntry (rep (symbolMul s t)) i j =
        rotEntry ((rep s).1 * turn s.2 (rep t).1, s.2 + t.2) i j := by decide +kernel
  have hm := Matrix.ext (hr s t)
  change rotZ (rep (symbolMul s t)) = rotZ ((rep s).1 * turn s.2 (rep t).1, s.2 + t.2) at hm
  rw [show T (rep (symbolMul s t)) = T ((rep s).1 * turn s.2 (rep t).1, s.2 + t.2) by
    simp only [T, hm]]
  exact T_mul _ _

private theorem symbolT_trace (b : Bool × Bool) :
    Matrix.trace (T (rep (b, 0))) = if b = (false, false) then 3 else -1 := by
  have h : ∀ a : Bool × Bool, Matrix.trace (rotZ (rep (a, 0))) =
      if a = (false, false) then (3 : ℤ) else -1 := by decide +kernel
  have ht : Matrix.trace (T (rep (b, 0))) =
      (Int.castRingHom ℂ) (Matrix.trace (rotZ (rep (b, 0)))) := by
    simp [T, Matrix.trace, Matrix.diag, map_sum]
  rw [ht, h]
  split_ifs <;> norm_num

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The order-12 rotation model, with each quotient letter repeated according to the
kernel size. The character comparison is needed only on the original derived group. -/
theorem bias_eq_grid_of_alternating_quotient {K : Type*} [Group K] [Fintype K] [DecidableEq K]
    (Y : Irrep G) (hd : Y.d = 3) (X : Irrep K) (hX : X.d = 3) (h12 : Fintype.card K = 12)
    (π : G →* K) (hπ : Function.Surjective π) (q : ℕ) (hq : Nat.card π.ker = q)
    (hχ : ∀ g ∈ commutator G, X.χ (π g) = Y.χ g) :
    Y.bias = (uniformTraceSum q (12*q-2) : ℂ) / (3 * ((12*q).factorial : ℂ)) := by
  classical
  obtain ⟨e⟩ := X.three_order12_alternating hX h12
  obtain ⟨hc, hχX⟩ := X.three_order12_character hX h12
  let f : K ≃ Symbol := e.toEquiv.trans symbolAlt.symm
  have hf₁ : f 1 = identitySymbol := by
    apply symbolAlt.injective
    rw [symbolAlt_one]
    change symbolAlt (symbolAlt.symm (e 1)) = 1
    rw [Equiv.apply_symm_apply, map_one]
  have hfm (x y : K) : f (x*y) = symbolMul (f x) (f y) := by
    apply symbolAlt.injective
    rw [symbolAlt_mul]
    change symbolAlt (symbolAlt.symm (e (x*y))) =
      symbolAlt (symbolAlt.symm (e x)) * symbolAlt (symbolAlt.symm (e y))
    simp only [Equiv.apply_symm_apply, map_mul]
  let p : K →* Multiplicative (ZMod 3) :=
    { toFun := fun g => Multiplicative.ofAdd (f g).2
      map_one' := by change Multiplicative.ofAdd (f 1).2 = 1; rw [hf₁]; rfl
      map_mul' := by intro x y; rw [hfm]; rfl }
  let A : K →* Matrix (Fin 3) (Fin 3) ℂ :=
    { toFun := fun g => T (rep (f g))
      map_one' := by change T (rep (f 1)) = 1; rw [hf₁]; exact T_one
      map_mul' := by intro x y; rw [hfm]; exact symbolT_mul _ _ }
  let M := A.comp π
  have hmap := map_commutator_of_surjective hπ
  have hdvd : 4 ∣ Nat.card (commutator G) := by
    simpa only [hmap, hc] using (commutator G).card_map_dvd π
  have heven : Even (Nat.card (commutator G)) :=
    even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans hdvd)
  have ht (o : Ordering G) : Matrix.trace (M (outcome o)) = Y.χ (outcome o) := by
    have ho := (allowed_even heven _).mp (outcome_allowed o)
    have hu : π (outcome o) ∈ commutator K := hmap ▸ Subgroup.mem_map_of_mem π ho
    let u : commutator K := ⟨π (outcome o), hu⟩
    have hk := Abelianization.commutator_subset_ker p u.property
    have hzero : (f (u : K)).2 = 0 := hk
    change Matrix.trace (T (rep (f (u : K)))) = Y.χ (outcome o)
    rw [← hχ _ ho]
    change Matrix.trace (T (rep (f (u : K)))) = X.χ (u : K)
    have hf0 : f (u : K) = ((f (u : K)).1, 0) := Prod.ext rfl hzero
    rw [hf0, symbolT_trace, hχX u]
    have heq : (f (u : K)).1 = (false, false) ↔ u = 1 := by
      constructor
      · intro h
        have hf : f (u : K) = f 1 := by rw [hf₁]; exact Prod.ext h hzero
        exact Subtype.ext (f.injective hf)
      · intro hu₁
        rw [hu₁]
        change (f 1).1 = _
        rw [hf₁]
    simp only [heq]
  let L : G → Symbol := f ∘ π
  have hcard (s : Symbol) : Fintype.card {g // L g = s} = q := by
    rw [← Nat.card_eq_fintype_card, ← hq]
    apply Nat.card_congr
    exact (Equiv.subtypeEquivRight (fun g => f.eq_symm_apply.symm)).trans
      (MonoidHom.fiberEquivKerOfSurjective hπ (f.symm s))
  have hn := card_eq_uniform_rotation L q hcard
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  have hsplit : 12*q = (12*q-2)+2 := by omega
  open Polar Polar.Three in
  have hpair :
      (∑ o : Ordering G, Y.χ (outcome o)) = (uniformTraceSum q (12*q-2) : ℂ) := by
    have h := trace_pair M (full G) (Fintype.card G)
    have hfull (g : G) : full G g = 1 := by
      simp [full, Finsupp.finsetSum_apply, Finsupp.single_apply]
    simp only [fact, hfull, Nat.factorial_one, Nat.cast_one, prod_const_one, one_mul, pow_one] at h
    have hp : (∏ g : G, letterForm (M g)) = uniformBlocks q := by
      change (∏ g : G, letterForm (T (rep (L g)))) = _
      have hv := (Fintype.prod_fiberwise' L (fun s => letterForm (T (rep s)))).symm
      simp only [prod_const, card_univ, hcard] at hv
      exact hv.trans (uniform_block_product q)
    rw [hp, coeff_trace_rep] at h
    change (∑ o : Ordering G, Matrix.trace (M (outcome o))) =
      pair (Matrix.trace (matrix ^ Fintype.card G)) (uniformBlocks q) at h
    simp_rw [ht] at h
    refine h.trans ?_
    have hw := uniform_pair_trace q (12*q-2)
    rw [← hsplit] at hw
    rw [hn, hw]
  rw [Irrep.bias, hd, hpair, hn, div_div]
  norm_num

theorem three_load_order12 (Y : Irrep G) (hd : Y.d = 3) (hn : Fintype.card G = 12) :
    load Y < 1 := by
  have hc : Nat.card (MonoidHom.id G).ker = 1 := by simp
  have hb := bias_eq_grid_of_alternating_quotient Y hd Y hd hn (MonoidHom.id G)
    Function.surjective_id 1 hc (fun _ _ => rfl)
  have h : ‖Y.bias‖ = ((uniformTraceSum 1 (12*1-2)).natAbs : ℝ) / (3*(12*1).factorial) := by
    rw [hb, norm_div, norm_mul, Complex.norm_intCast, Complex.norm_ofNat, Complex.norm_natCast,
      Nat.cast_natAbs, Int.cast_abs]
  simpa using load_lt_of_gridCheck Y 1 1 1 (by decide) (by decide) hn (by decide) h gridCheck12

end TP144.Rot

#print axioms TP144.Rot.bias_eq_grid_of_alternating_quotient
#print axioms TP144.Rot.three_load_order12
