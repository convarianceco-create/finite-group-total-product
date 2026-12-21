module

public import Proof.DegreeDvd
public import Proof.Upper
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section

/-! A degree-two bias vanishes when the group order is twice an odd integer. -/
noncomputable section

namespace TotalProduct.Irrep
open Finset
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (Y : Irrep G)

omit [DecidableEq G] in
private theorem odd_kernel_eigenline (hd : Y.d = 2) (f : G →* ℤˣ) (hodd : Odd (Nat.card f.ker)) :
    ∃ u : Y.V, u ≠ 0 ∧ ∀ g ∈ f.ker, ∃ c : ℂ, Y.ρ g u = c • u := by
  classical
  let H := f.ker
  let : Fintype H := Fintype.ofFinite _
  let σ : Representation ℂ H Y.V := Y.ρ.comp H.subtype
  have hred : ¬ Representation.IsIrreducible σ := by
    intro h
    let X : Irrep H := { V := Y.V, ρ := σ, irr := h }
    have he := X.degree_dvd
    change Y.d ∣ Fintype.card H at he
    rw [hd, ← Nat.card_eq_fintype_card] at he
    exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr he)) hodd
  have : Nontrivial (Subrepresentation σ) :=
    nontrivial_of_ne ⊥ ⊤ fun h =>
      (bot_ne_top : (⊥ : Submodule ℂ Y.V) ≠ ⊤) (congrArg Subrepresentation.toSubmodule h)
  obtain ⟨U,hU₀,hU₁⟩ : ∃ U : Subrepresentation σ, U ≠ ⊥ ∧ U ≠ ⊤ := by
    by_contra! hc
    exact hred ⟨fun U => or_iff_not_imp_left.mpr (hc U)⟩
  have hb : U.toSubmodule ≠ ⊥ := fun h => hU₀ (Subrepresentation.toSubmodule_injective h)
  have ht : U.toSubmodule ≠ ⊤ := fun h => hU₁ (Subrepresentation.toSubmodule_injective h)
  have : Nontrivial U.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hb
  have hU : Module.finrank ℂ U.toSubmodule = 1 := by
    have hp : 0 < Module.finrank ℂ U.toSubmodule := Module.finrank_pos
    have hl := Submodule.finrank_lt ht
    change _ < Y.d at hl
    omega
  obtain ⟨v,hv⟩ := exists_ne (0 : U.toSubmodule)
  have hv' : (v : Y.V) ≠ 0 := fun h => hv (Subtype.ext h)
  refine ⟨v, hv', fun g hg => ?_⟩
  let w : U.toSubmodule := ⟨Y.ρ g v, U.apply_mem_toSubmodule ⟨g,hg⟩ v.property⟩
  obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one hU hv w
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

omit [DecidableEq G] in
private theorem char_zero_outside_odd_kernel (hd : Y.d = 2) (f : G →* ℤˣ)
    (hodd : Odd (Nat.card f.ker)) (g : G) (hg : f g = -1) : Y.χ g = 0 := by
  classical
  obtain ⟨u,hu,hU⟩ := Y.odd_kernel_eigenline hd f hodd
  have hv : ∀ c : ℂ, c • u ≠ Y.ρ g u := by
    intro c hc
    let L := Submodule.span ℂ ({u} : Set Y.V)
    have hall (a : G) : ∃ z : ℂ, Y.ρ a u = z • u := by
      have h : ∀ t : ℤˣ, t = 1 ∨ t = -1 := by decide +kernel
      rcases h (f a) with ha | ha
      · exact hU a ha
      · have hk : g⁻¹*a ∈ f.ker := by
          change f (g⁻¹*a) = 1
          rw [map_mul,map_inv,hg,ha,inv_mul_cancel]
        obtain ⟨z,hz⟩ := hU (g⁻¹*a) hk
        refine ⟨z*c, ?_⟩
        have ha' : a = g * (g⁻¹*a) := by simp
        rw [ha', map_mul, Module.End.mul_apply, hz, map_smul, ← hc, smul_smul]
    let W : Subrepresentation Y.ρ :=
      ⟨L, fun a v hv => by
        obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hv
        obtain ⟨z,hz⟩ := hall a
        apply Submodule.mem_span_singleton.mpr
        exact ⟨t*z, by rw [map_smul,hz,smul_smul]⟩⟩
    have hW₀ : W ≠ ⊥ := by
      intro h
      have hl : u ∈ W.toSubmodule := Submodule.subset_span (by simp)
      rw [h] at hl
      exact hu hl
    have htop := (eq_bot_or_eq_top W).resolve_left hW₀
    have h1 : L = ⊤ := congrArg Subrepresentation.toSubmodule htop
    have hrank := finrank_span_singleton (K := ℂ) hu
    change Module.finrank ℂ L = 1 at hrank
    rw [h1, finrank_top] at hrank
    change Y.d = 1 at hrank
    omega
  have hi : LinearIndependent ℂ ![u,Y.ρ g u] := (LinearIndependent.pair_iff' hu).mpr hv
  let b := basisOfLinearIndependentOfCardEqFinrank hi (by simpa [Irrep.d] using hd.symm)
  have hb₀ : b 0 = u := by simp [b]
  have hb₁ : b 1 = Y.ρ g u := by simp [b]
  have hg₂ : g*g ∈ f.ker := by
    change f (g*g) = 1
    rw [map_mul,hg,neg_mul_neg,one_mul]
  obtain ⟨z,hz⟩ := hU (g*g) hg₂
  have h₀ : Y.ρ g (b 0) = b 1 := by rw [hb₀, hb₁]
  have h₁ : Y.ρ g (b 1) = z • b 0 := by rw [hb₁, ← Module.End.mul_apply, ← map_mul, hz, hb₀]
  change LinearMap.trace ℂ Y.V (Y.ρ g) = _
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Fin.sum_univ_two]
  simp [LinearMap.toMatrix_apply, h₀,h₁]

theorem two_bias_eq_zero_of_card_mod_four_two (hd : Y.d = 2) (hn : Fintype.card G % 4 = 2) :
    Y.bias = 0 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card 2 (by omega : 2 ∣ Fintype.card G)
  have hx₁ : x ≠ 1 := by intro h; rw [h,orderOf_one] at hx; omega
  let leftReg := MulAction.toPermHom G G
  let f := Equiv.Perm.sign.comp leftReg
  have hx₂ : (leftReg x)^2 = 1 := by rw [← map_pow, ← hx, pow_orderOf_eq_one, map_one]
  let : IsEmpty (Function.fixedPoints (leftReg x)) := by
    refine ⟨fun ⟨y, hy⟩ => hx₁ ?_⟩
    change x*y = y at hy
    exact mul_right_cancel (hy.trans (one_mul y).symm)
  have hOdd : Odd (Fintype.card G / 2) := Nat.odd_iff.mpr (by omega)
  have hfx : f x = -1 := by
    change Equiv.Perm.sign (leftReg x) = _
    have hzero : Fintype.card (Function.fixedPoints (leftReg x)) = 0 :=
      Fintype.card_eq_zero_iff.mpr inferInstance
    rw [Equiv.Perm.sign_of_pow_two_eq_one hx₂, hzero, Nat.sub_zero, hOdd.neg_one_pow]
  have hsurj : Function.Surjective f := by
    intro t
    have h : ∀ y : ℤˣ, y = 1 ∨ y = -1 := by decide +kernel
    rcases h t with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨x, hfx⟩
  let H := f.ker
  let : Fintype H := Fintype.ofFinite _
  have hH : Nat.card H = Fintype.card G / 2 := by
    have h := H.index_mul_card
    have he : H.index = 2 := by
      rw [show H = f.ker from rfl, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj,
        Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_units_int]
    rw [he, Nat.card_eq_fintype_card (α := G)] at h
    omega
  have hcard (t : ℤˣ) : Fintype.card {g // f g = t} = Fintype.card H :=
    Fintype.card_congr (MonoidHom.fiberEquivKerOfSurjective hsurj t)
  have hprod : (∏ g : G, f g) = -1 := by
    have h := (Fintype.prod_fiberwise' f (fun t => t)).symm
    simp only [prod_const, card_univ, hcard] at h
    have hp : (∏ t : ℤˣ, t) = -1 := by decide +kernel
    rw [h, Finset.prod_pow, hp, ← Nat.card_eq_fintype_card, hH, hOdd.neg_one_pow]
  have hχ (a : Ordering G) : Y.χ (outcome a) = 0 := by
    apply Y.char_zero_outside_odd_kernel hd f (hH ▸ hOdd)
    rw [outcome, map_list_prod, List.map_ofFn, List.prod_ofFn]
    exact (Fintype.prod_equiv a _ _ (fun _ => rfl)).trans hprod
  simp [Irrep.bias, hχ]

theorem two_load_eq_zero_of_card_mod_four_two (hd : Y.d = 2) (hn : Fintype.card G % 4 = 2) :
    load Y = 0 := by
  simp [load, Y.two_bias_eq_zero_of_card_mod_four_two hd hn]

end TotalProduct.Irrep

#print axioms TotalProduct.Irrep.two_bias_eq_zero_of_card_mod_four_two
#print axioms TotalProduct.Irrep.two_load_eq_zero_of_card_mod_four_two
