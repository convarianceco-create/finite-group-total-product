module

public import Proof.WGSpinImageQuaternion
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour

@[expose] public section

/-! Klein four in the projective derived group lifts to quaternion order eight. -/
noncomputable section
namespace TP144.Qu
open TotalProduct

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
theorem image_derived_quaternion_of_projective_klein (X : Irrep G) (hd : X.d = 2)
    [IsKleinFour (commutator (G ⧸ X.scalarSubgroup))] :
    Nonempty (commutator X.ρ.toHomUnits.range ≃* Q) := by
  classical
  let E := Module.End ℂ X.V
  let R := X.ρ.toHomUnits.range
  let D := commutator R
  let P := commutator (G ⧸ X.scalarSubgroup)
  let f := X.ρ.toHomUnits.rangeRestrict
  let p := QuotientGroup.mk' X.scalarSubgroup
  have hf : Function.Surjective f := X.ρ.toHomUnits.rangeRestrict_surjective
  have hp : Function.Surjective p := QuotientGroup.mk'_surjective _
  have : Finite R := Finite.of_surjective f hf
  let v : commutator G →* D :=
    (MulEquiv.subgroupCongr (map_commutator_of_surjective hf)).toMonoidHom.comp (f.subgroupMap (commutator G))
  let w : commutator G →* P :=
    (MulEquiv.subgroupCongr (map_commutator_of_surjective hp)).toMonoidHom.comp (p.subgroupMap (commutator G))
  have hv : Function.Surjective v :=
    (MulEquiv.subgroupCongr (map_commutator_of_surjective hf)).surjective.comp (f.subgroupMap_surjective _)
  have hw : Function.Surjective w :=
    (MulEquiv.subgroupCongr (map_commutator_of_surjective hp)).surjective.comp (p.subgroupMap_surjective _)
  let A : D →* E := ((Units.coeHom E).comp (Subgroup.subtype R)).comp D.subtype
  have hA : Function.Injective A :=
    Units.val_injective.comp (Subtype.val_injective.comp Subtype.val_injective)
  have hAv (g : commutator G) : A (v g) = X.ρ (g : G) := rfl
  have hwker (g : commutator G) : w g = 1 ↔ (g : G) ∈ X.scalarSubgroup :=
    Subtype.ext_iff.trans (QuotientGroup.eq_one_iff _)
  have hker : v.ker ≤ w.ker := by
    intro g hg
    apply (hwker g).mpr
    apply (X.mem_scalarSubgroup_iff _).mpr
    refine ⟨1, ?_⟩
    have he := congrArg A (MonoidHom.mem_ker.mp hg)
    rw [hAv, map_one] at he
    simpa using he
  let m := v.liftOfSurjective hv ⟨w,hker⟩
  have hm (a : commutator G) : m (v a) = w a :=
    v.liftOfRightInverse_comp_apply (Function.surjInv hv) (Function.rightInverse_surjInv hv) ⟨w,hker⟩ a
  have hsur : Function.Surjective m := by
    intro y
    obtain ⟨a,rfl⟩ := hw y
    exact ⟨v a,hm a⟩
  have hscalar (x : D) : x ∈ m.ker ↔ ∃ z : ℂ, A x = z • (1 : E) := by
    obtain ⟨a,rfl⟩ := hv x
    change m (v a) = 1 ↔ _
    rw [hm, hwker, hAv]
    exact X.mem_scalarSubgroup_iff _
  have hsign (x : m.ker) : A x.val = 1 ∨ A x.val = -1 := by
    obtain ⟨z,hz⟩ := (hscalar x.val).mp x.property
    obtain ⟨a,ha⟩ := hv x.val
    rw [←ha,hAv] at hz
    have ht : X.χ (a : G) = z*2 := by
      change LinearMap.trace ℂ X.V (X.ρ (a : G)) = _
      rw [hz,map_smul,LinearMap.trace_one,smul_eq_mul,show Module.finrank ℂ X.V = 2 from hd]
      rfl
    have hs := TensorTest.derived_CH hd a
    rw [hz, smul_mul_smul_comm, one_mul, ht, smul_smul] at hs
    have hsz : (z*z+1) • (1 : E) = (z*2*z) • (1 : E) := by
      simpa only [add_smul, one_smul] using hs
    have hzz : z*z = 1 := by
      have he := smul_left_injective ℂ (one_ne_zero : (1 : E) ≠ 0) hsz
      linear_combination -he
    rw [←ha,hAv,hz]
    rcases mul_self_eq_one_iff.mp hzz with rfl | rfl <;> simp
  have hinv (x : D) (hx : x*x = 1) : x ∈ m.ker := by
    obtain ⟨a,rfl⟩ := hv x
    have hh := congrArg A hx
    rw [map_mul, hAv, map_one] at hh
    have he := TensorTest.derived_CH hd a
    rw [hh, ← two_smul ℂ] at he
    have ht : X.χ (a : G) ≠ 0 := by
      intro ht
      rw [ht, zero_smul] at he
      exact smul_ne_zero (by norm_num) (one_ne_zero : (1 : E) ≠ 0) he
    apply (hscalar _).mpr
    rw [hAv]
    refine ⟨2 / X.χ (a : G), ?_⟩
    calc
      _ = (X.χ (a : G))⁻¹ • (X.χ (a : G) • X.ρ (a : G)) := (inv_smul_smul₀ ht _).symm
      _ = _ := by rw [← he, smul_smul, mul_comm, ← div_eq_mul_inv]
  have hne : (-1 : E) ≠ 1 := by
    intro h
    have he : (-1 : ℂ) • (1 : E) = (1 : ℂ) • (1 : E) := by simpa using h
    have hz := smul_left_injective ℂ (one_ne_zero : (1 : E) ≠ 0) he
    norm_num at hz
  have hle : Nat.card m.ker ≤ 2 := by
    let k (x : m.ker) : Bool := if A x.val = 1 then true else false
    have hi : Function.Injective k := by
      intro x y h
      rcases hsign x with hx | hx <;> rcases hsign y with hy | hy
      · exact Subtype.ext (hA (hx.trans hy.symm))
      · simp [k,hx,hy,hne] at h
      · simp [k,hx,hy,hne] at h
      · exact Subtype.ext (hA (hx.trans hy.symm))
    simpa using Nat.card_le_card_of_injective k hi
  have hP : Nat.card P = 4 := IsKleinFour.card_four
  have hker₂ : Nat.card m.ker = 2 := by
    by_contra! h
    have h1 : Nat.card m.ker = 1 := by have := Nat.card_pos (α := m.ker); omega
    have hmj := (MonoidHom.ker_eq_bot_iff m).mp ((Subgroup.eq_bot_iff_card _).mpr h1)
    have he (y : P) : y = 1 := by
      obtain ⟨x,rfl⟩ := hsur y
      exact hinv x (hmj (by rw [map_mul, IsKleinFour.mul_self, map_one]))
    have : Subsingleton P := ⟨fun x y => (he x).trans (he y).symm⟩
    have h := Nat.card_of_subsingleton (1 : P)
    omega
  have hD : Nat.card D = 8 := by
    have he := m.ker.index_mul_card
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsur, Subgroup.card_top, hP, hker₂] at he
    omega
  have : Nontrivial m.ker := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c,hc⟩ := exists_ne (1 : m.ker)
  have hc' : (c : D) ≠ 1 := fun h => hc (Subtype.ext h)
  have hcA : A c.val = -1 := (hsign c).resolve_left fun he => hc' (hA (he.trans A.map_one.symm))
  have hk (x : D) (hx : x ∈ m.ker) : x = 1 ∨ x = c := by
    rcases hsign ⟨x,hx⟩ with he | he
    · exact Or.inl (hA (he.trans A.map_one.symm))
    · exact Or.inr (hA (he.trans hcA.symm))
  have hc₂ : (c : D)*(c : D) = 1 := hA (by rw [map_mul,hcA,neg_mul_neg,one_mul,map_one])
  apply TensorTest.q8_of_squares hD (c : D) hc' hc₂
  intro x hx hx'
  have hs : x*x ∈ m.ker := by change m (x*x) = 1; rw [map_mul, IsKleinFour.mul_self]
  exact (hk _ hs).resolve_left (fun he => (hk x (hinv x he)).elim hx hx')

/-- The exact spin coefficient applies to every tetrahedral projective quotient,
including groups whose derived subgroup has a nontrivial kernel in the representation. -/
theorem norm_bias_eq_spin_answer_of_projective_alternating (X : Irrep G) (hd : X.d = 2)
    (h : Nonempty ((G ⧸ X.scalarSubgroup) ≃* alternatingGroup (Fin 4))) :
    ∃ q : ℕ, Fintype.card G = 12*q ∧
      ‖X.bias‖ = ((Four.answer q).natAbs : ℝ) / ((2 : ℝ)^(12*q) * (2*(12*q).factorial)) := by
  obtain ⟨e⟩ := h
  have h₄ : Nat.card (Fin 4) = 4 := by simp
  have hmap := (map_commutator_of_surjective (f := e.toMonoidHom) e.surjective).trans
    (alternatingGroup.kleinFour_eq_commutator h₄).symm
  let d := (e.subgroupMap (commutator (G ⧸ X.scalarSubgroup))).trans (MulEquiv.subgroupCongr hmap)
  have hk := alternatingGroup.kleinFour_isKleinFour h₄
  let : IsKleinFour (commutator (G ⧸ X.scalarSubgroup)) :=
    ⟨(Nat.card_congr d.toEquiv).trans hk.card_four, (Monoid.exponent_eq_of_mulEquiv d).trans hk.exponent_two⟩
  exact norm_bias_eq_spin_answer_of_image_quaternion X hd
    (Nonempty.map MulEquiv.symm (image_derived_quaternion_of_projective_klein X hd))

end TP144.Qu

#print axioms TP144.Qu.image_derived_quaternion_of_projective_klein

#print axioms TP144.Qu.norm_bias_eq_spin_answer_of_projective_alternating
