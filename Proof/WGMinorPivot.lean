module

public import Proof.WGMinorNorm

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Adjoin a fixed pivot to a partial permutation, preserving the sign. -/

noncomputable section
open Finset

namespace TotalProduct.Fock.MinorTerm

variable {I : Type*} [DecidableEq I]

private def awayEquiv (a : I) (S : Finset I) (ha : a ∉ S) :
    S ≃ {i : (insert a S : Finset I) // i.val ≠ a} where
  toFun i := ⟨⟨i.val, mem_insert_of_mem i.2⟩, fun h => ha (h ▸ i.2)⟩
  invFun i := ⟨i.val.val, (mem_insert.mp i.val.2).resolve_left i.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

def pivot (a : I) (S : Finset I) : (insert a S : Finset I) := ⟨a, mem_insert_self a S⟩

private theorem fixes_complement (a : I) (S : Finset I) (σ : Equiv.Perm (insert a S : Finset I))
    (hσ : σ (pivot a S) = pivot a S) (i : (insert a S : Finset I)) : (σ i).val ≠ a ↔ i.val ≠ a := by
  have hp (j : (insert a S : Finset I)) : j.val = a ↔ j = pivot a S :=
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have he : σ i = pivot a S ↔ i = pivot a S :=
    ⟨fun h => σ.injective (h.trans hσ.symm), fun h => h ▸ hσ⟩
  exact not_congr ((hp (σ i)).trans (he.trans (hp i).symm))

/-- Permutations of the old rows correspond to permutations fixing the new row. -/
def fixedEquiv (a : I) (S : Finset I) (ha : a ∉ S) :
    Equiv.Perm S ≃ {σ : Equiv.Perm (insert a S : Finset I) // σ (pivot a S) = pivot a S} where
  toFun σ := ⟨Equiv.Perm.ofSubtype ((awayEquiv a S ha).permCongr σ),
    Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp [pivot])⟩
  invFun σ := (awayEquiv a S ha).symm.permCongr (σ.val.subtypePerm (fixes_complement a S σ.val σ.2))
  left_inv σ := by
    dsimp only
    rw [Equiv.Perm.subtypePerm_ofSubtype]
    exact (awayEquiv a S ha).permCongr.symm_apply_apply σ
  right_inv σ := by
    apply Subtype.ext
    show Equiv.Perm.ofSubtype ((awayEquiv a S ha).permCongr
      ((awayEquiv a S ha).symm.permCongr (σ.val.subtypePerm _))) = σ.val
    rw [show (awayEquiv a S ha).permCongr ((awayEquiv a S ha).symm.permCongr (σ.val.subtypePerm _)) =
      σ.val.subtypePerm (fixes_complement a S σ.val σ.2) from (awayEquiv a S ha).permCongr.apply_symm_apply _]
    exact Equiv.Perm.ofSubtype_subtypePerm _ (fun i hi h => hi (by rw [show i = pivot a S from Subtype.ext h]; exact σ.2))

def addFixed (T : MinorTerm I) (a : I) (ha : a ∉ T.rows) : MinorTerm I :=
  ⟨insert a T.rows, (fixedEquiv a T.rows ha T.perm).val⟩

theorem addFixed_sign (T : MinorTerm I) (a : I) (ha : a ∉ T.rows) :
    Equiv.Perm.sign (T.addFixed a ha).perm = Equiv.Perm.sign T.perm := by
  change Equiv.Perm.sign (Equiv.Perm.ofSubtype ((awayEquiv a T.rows ha).permCongr T.perm)) = _
  rw [Equiv.Perm.sign_ofSubtype, Equiv.Perm.sign_permCongr]

theorem addFixed_edges (T : MinorTerm I) (a : I) (ha : a ∉ T.rows) :
    (T.addFixed a ha).edges = insert (a,a) T.edges := by
  let S := T.rows
  let E := awayEquiv a S ha
  let σ := T.perm
  let τ := (fixedEquiv a S ha σ).val
  have happ (i : S) : τ (E i).val = (E (σ i)).val :=
    Equiv.Perm.ofSubtype_apply_coe (E.permCongr σ) (E i) |>.trans (by rfl)
  have hp : τ (pivot a S) = pivot a S := (fixedEquiv a S ha σ).2
  ext ij
  change ij ∈ univ.image (fun i : (insert a S : Finset I) => (i.val,(τ i).val)) ↔
    ij ∈ insert (a,a) T.edges
  rw [mem_insert]
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    by_cases hi : i.val = a
    · have hi' : i = pivot a S := Subtype.ext hi
      left
      rw [hi', hp]
      rfl
    · obtain ⟨j,hj⟩ := E.surjective ⟨i,hi⟩
      have hji : (E j).val = i := congrArg Subtype.val hj
      rw [← hji, happ]
      exact Or.inr (mem_image_of_mem _ (mem_univ j))
  · rintro (rfl | h)
    · exact mem_image.mpr ⟨pivot a S, mem_univ _, by rw [hp]; rfl⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨(E i).val, mem_univ _, by rw [happ]; rfl⟩

end TotalProduct.Fock.MinorTerm

#print axioms TotalProduct.Fock.MinorTerm.fixedEquiv
#print axioms TotalProduct.Fock.MinorTerm.addFixed_edges
