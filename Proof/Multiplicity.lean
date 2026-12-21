module

public import Proof.Regular

@[expose] public section

/-!
# Multiplicities of the regular decomposition and restrictions on degree masses

All sums here count *copies* of irreducible constituents. We use ordinary
complex character orthogonality to recover their multiplicities, then derive
the degree-squared divisibility of class-invariant mass. No enumeration of
all complex representations is assumed.
-/
noncomputable section
namespace TotalProduct
open Representation
open scoped Classical

universe u
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    {ι : Type*} [Fintype ι] (R : ι → Irrep G)
    (hr : ∀ g : G, (∑ i, (R i).χ g) =
       if g = 1 then (Fintype.card G : ℂ) else 0)

private theorem cardnz (G : Type u) [Group G] [Fintype G] :
    (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'

omit [DecidableEq G] in
theorem Irrep.equiv_iff_χ_eq (X Y : Irrep G) :
    Nonempty (Representation.Equiv X.ρ Y.ρ) ↔ X.χ = Y.χ := by
  constructor
  · rintro ⟨φ⟩
    exact Representation.char_iso φ
  intro e
  let _ := invertibleOfNonzero (cardnz G)
  have eq : X.ρ.character = Y.ρ.character := e
  have h := Representation.char_orthonormal Y.ρ X.ρ
  rw [eq, Representation.char_orthonormal Y.ρ Y.ρ] at h
  by_contra hh
  have hrfl : Nonempty (Representation.Equiv Y.ρ Y.ρ) := ⟨Representation.Equiv.refl _⟩
  simp [hh, hrfl] at h

include hr in
/-- Orthogonality determines the multiplicity of *every* irreducible in the family. -/
theorem regular_multiplicity (X : Irrep G) :
    (∑ i, if Nonempty (Representation.Equiv X.ρ (R i).ρ) then (1 : ℕ) else 0) = X.d := by
  let _ := invertibleOfNonzero (cardnz G)
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_sum]
  calc
    _ = ∑ i, (Nat.card G : ℂ)⁻¹ *
        ∑ g : G, (R i).χ g * X.χ g⁻¹ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Irrep.χ, Representation.char_orthonormal, Nat.cast_ite, Nat.cast_one,
            Nat.cast_zero]
    _ = (Nat.card G : ℂ)⁻¹ * ∑ g : G, (∑ i, (R i).χ g) * X.χ g⁻¹ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [Finset.sum_mul]
    _ = _ := by
        simp_rw [hr]
        simp [ite_mul, ← Nat.card_eq_fintype_card, inv_mul_cancel_left₀ (cardnz G)]

include hr in
theorem regular_character_multiplicity (X : Irrep G) :
    (Finset.univ.filter (fun i => (R i).χ = X.χ)).card = X.d := by
  rw [Finset.card_filter]
  simpa only [Irrep.equiv_iff_χ_eq, eq_comm (a := X.χ)] using regular_multiplicity R hr X

include hr in
/-- A union of character classes of fixed degree `m` has total regular
dimension divisible by `m²`. -/
theorem regular_mass_dvd (m : ℕ) (P : Irrep G → Prop) [DecidablePred P]
    (hd : ∀ X, P X → X.d = m) (hc : ∀ X Y, X.χ = Y.χ → P X → P Y) :
    m^2 ∣ ∑ i, if P (R i) then (R i).d else 0 := by
  let f := fun i => (R i).χ
  let t := Finset.univ.image f
  have hmem : ∀ i ∈ Finset.univ, f i ∈ t :=
    fun i hi => Finset.mem_image_of_mem f hi
  rw [← Finset.sum_fiberwise_of_maps_to hmem]
  refine Finset.dvd_sum fun ψ _ => ?_
  by_cases he : ∃ i, f i = ψ ∧ P (R i)
  · obtain ⟨j,rfl,hj⟩ := he
    have hcard : (Finset.univ.filter (fun i => f i = f j)).card = m :=
      (regular_character_multiplicity R hr (R j)).trans (hd _ hj)
    have hsum : (∑ i ∈ Finset.univ.filter (fun i => f i = f j),
        if P (R i) then (R i).d else 0) = m ^ 2 := by
      calc
        _ = ∑ _i ∈ Finset.univ.filter (fun i => f i = f j), m := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hp := hc (R j) (R i) (Finset.mem_filter.mp hi).2.symm hj
            simp [hp, hd _ hp]
        _ = _ := by rw [Finset.sum_const, smul_eq_mul, hcard, pow_two]
    exact dvd_of_eq hsum.symm
  · convert! dvd_zero (m^2) using 1
    refine Finset.sum_eq_zero fun i hi => ?_
    exact ite_eq_right (fun h => he ⟨i, (Finset.mem_filter.mp hi).2, h⟩)

include hr in
theorem regular_degree_mass_dvd (m : ℕ) :
    m^2 ∣ ∑ i, if (R i).d = m then (R i).d else 0 := by
  apply regular_mass_dvd R hr m (fun X => X.d = m) (fun _ h => h)
  intro X Y h hd
  have e := congrFun h 1
  simp only [Irrep.χ_one, Nat.cast_inj] at e
  exact e.symm.trans hd

/-- Multiplicity of a third constituent in a tensor product. -/
def tensorEntry (X Y Z : Irrep G) : ℕ :=
  Module.finrank ℂ (Representation.IntertwiningMap Z.ρ (X.ρ.tprod Y.ρ))

omit [DecidableEq G] in
theorem tensorEntry_character (X Y Z : Irrep G) :
    (tensorEntry X Y Z : ℂ) = (Nat.card G : ℂ)⁻¹ *
      ∑ g : G, X.χ g * Y.χ g * Z.χ g⁻¹ := by
  let _ := invertibleOfNonzero (cardnz G)
  simpa only [Representation.char_tensor, Pi.mul_apply, Irrep.χ, tensorEntry] using
    (Representation.card_inv_mul_sum_char_mul_char_eq_finrank
      Z.ρ (X.ρ.tprod Y.ρ)).symm

include hr in
theorem regular_tensor_row (X Y : Irrep G) :
    ∑ i, tensorEntry X Y (R i) = X.d * Y.d := by
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_sum]
  simp_rw [tensorEntry_character]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hr]
  simp [mul_ite, ← Nat.card_eq_fintype_card, inv_mul_cancel_left₀ (cardnz G),
    mul_comm _ (Nat.card G : ℂ)]

include hr in
theorem regular_tensor_column (X Y : Irrep G) :
    ∑ i, tensorEntry X (R i) Y = X.d * Y.d := by
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_sum]
  simp_rw [tensorEntry_character]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hr]
  simp [mul_ite, ite_mul, ← Nat.card_eq_fintype_card, inv_mul_cancel_left₀ (cardnz G),
    mul_comm _ (Nat.card G : ℂ), mul_assoc]

include hr in
/-- Tensor exclusion forces the excluded regular mass to be at most half.
This is the counting step, explicitly conditional on the stated exclusion. -/
theorem regular_mass_le_half (X : Irrep G) (P : Irrep G → Prop) [DecidablePred P]
    (hex : ∀ Y Z, P Y → P Z → tensorEntry X Y Z = 0) :
    2 * (∑ i, if P (R i) then (R i).d else 0) ≤ Fintype.card G := by
  let S := Finset.univ.filter (fun i => P (R i))
  let T := Finset.univ.filter (fun i => ¬P (R i))
  have hh : X.d * (∑ i ∈ S, (R i).d) ≤ X.d * (∑ j ∈ T, (R j).d) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    conv_lhs => arg 2; ext i; rw [← regular_tensor_row R hr]
    conv_rhs => arg 2; ext j; rw [← regular_tensor_column R hr]
    calc
      _ = ∑ i ∈ S, ∑ j ∈ T, tensorEntry X (R i) (R j) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        unfold T
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hp : P (R j)
        · simp [hp, hex _ _ (Finset.mem_filter.mp hi).2 hp]
        · simp [hp]
      _ ≤ ∑ j ∈ T, ∑ i, tensorEntry X (R i) (R j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun j _ => ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => Nat.zero_le _)
  have htotal : (∑ i ∈ S, (R i).d) + (∑ i ∈ T, (R i).d) = Fintype.card G := by
    unfold S T
    rw [Finset.sum_filter_add_sum_filter_not]
    have e := hr 1
    simp only [Irrep.χ_one, ite_true] at e
    exact_mod_cast e
  rw [← htotal, ← Finset.sum_filter (fun i => P (R i)) (fun i => (R i).d), two_mul]
  exact Nat.add_le_add_left (Nat.le_of_mul_le_mul_left hh X.d_pos) _

end TotalProduct

