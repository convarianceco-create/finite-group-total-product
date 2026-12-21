module

public import Proof.Saturation
public import Proof.NoTetra
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.GroupTheory.Sylow

@[expose] public section

/-! An order-36 group has at least two linear characters. -/

namespace TotalProduct
open TensorTest

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
theorem commutator_ne_top_order36 (hn : Fintype.card G = 36) : commutator G ≠ ⊤ := by
  classical
  have hcard : Nat.card G = 36 := (Nat.card_eq_fintype_card).trans hn
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let P : Sylow 3 G := Classical.choice inferInstance
  have hp : Nat.card P = 9 := by
    rw [P.card_eq_multiplicity, hcard]
    decide +kernel
  have hi : P.index = 4 := by
    have h := P.1.index_mul_card
    change P.index * Nat.card P = Nat.card G at h
    rw [hp,hcard] at h
    omega
  have hd := P.card_dvd_index
  rw [hi] at hd
  have hmod := card_sylow_modEq_one 3 G
  have hn' : Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 4) hd
    exact (show ∀ n : Fin 5, n.val ∣ 4 → n.val ≡ 1 [MOD 3] → n.val = 1 ∨ n.val = 4 by decide)
      ⟨Nat.card (Sylow 3 G), Nat.lt_succ_of_le hle⟩ hd hmod
  rcases hn' with h1 | h4
  · have : Subsingleton (Sylow 3 G) := (Nat.card_eq_one_iff_unique.mp h1).1
    let := P.normal_of_subsingleton
    have hP : Nat.card (G ⧸ P.1) = 4 := hi
    have hcomm : IsMulCommutative (G ⧸ P.1) :=
      IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hP
    have hs := Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hcomm
    intro h
    rw [h, top_le_iff] at hs
    rw [hs, Subgroup.index_top] at hi
    omega
  · let f : G →* Equiv.Perm (Sylow 3 G) := MulAction.toPermHom G (Sylow 3 G)
    have : Group.IsSolvable (Equiv.Perm (Sylow 3 G)) := Equiv.Perm.isSolvable (by omega)
    have : Nontrivial (Sylow 3 G) := by
      by_contra h
      have : Subsingleton (Sylow 3 G) := not_nontrivial_iff_subsingleton.mp h
      have he := Nat.card_of_subsingleton P
      omega
    obtain ⟨Q,Q',hQ⟩ := exists_pair_ne (Sylow 3 G)
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G Q Q'
    have hne : f g ≠ 1 := by
      intro h
      have he : g • Q = Q := congrArg (fun a : Equiv.Perm (Sylow 3 G) => a Q) h
      exact hQ (he.symm.trans hg)
    have : Nontrivial f.range := ⟨⟨f g,⟨g,rfl⟩⟩,1,fun h => hne (congrArg Subtype.val h)⟩
    intro h
    have hmap := map_commutator_of_surjective f.rangeRestrict_surjective
    rw [h, ← MonoidHom.range_eq_map, f.rangeRestrict.range_eq_top_of_surjective f.rangeRestrict_surjective] at hmap
    exact (Group.IsSolvable.commutator_lt_top_of_nontrivial f.range).ne hmap.symm

theorem linear_weight_ge_two_order36 {ι : Type} [Fintype ι] (R : ι → Irrep G)
    (hr : IsRegular R) (hn : Fintype.card G = 36) : 2 ≤ OrdinaryEstimates.weight R 1 := by
  have h := TensorTest.linear_count R hr
  have hcount : OrdinaryEstimates.weight R 1 = linCount R := by
    unfold OrdinaryEstimates.weight linCount
    exact Finset.sum_congr rfl fun i _ => by split_ifs with he <;> simp [he]
  have hcard := Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr (commutator_ne_top_order36 hn))
  rw [Subgroup.card_top, Nat.card_eq_fintype_card (α := G), hn] at hcard
  rw [hcount]
  by_contra! hlt
  have hpos : 1 ≤ linCount R := by
    rw [← hcount]
    exact OrdinaryEstimates.one_weight R hr
  have he : linCount R = 1 := by omega
  rw [he, one_mul, hn] at h
  omega

end TotalProduct

#print axioms TotalProduct.commutator_ne_top_order36
#print axioms TotalProduct.linear_weight_ge_two_order36
