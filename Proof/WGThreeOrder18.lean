module

public import Proof.WGThreeOrder15_33
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section

/-! Irreducibles have degree at most the index of an abelian normal subgroup. -/

noncomputable section
open Finset
open scoped IsMulCommutative

namespace TotalProduct.Irrep

private theorem common_eigenvector {I : Type*} [DecidableEq I] (s : Finset I)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (A : I → Module.End ℂ V) (hA : ∀ i j, Commute (A i) (A j)) :
    ∃ v : V, v ≠ 0 ∧ ∀ i ∈ s, ∃ a : ℂ, A i v = a • v := by
  induction s using Finset.induction_on generalizing V with
  | empty =>
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    exact ⟨v,hv,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a,ha⟩ := (A i).exists_eigenvalue
    let E := (A i).eigenspace a
    obtain ⟨v,hv⟩ := ha.exists_hasEigenvector
    let : Nontrivial E := nontrivial_of_ne (⟨v,hv.1⟩ : E) 0 (by
      intro h
      exact hv.2 (congrArg Subtype.val h))
    have hE (j : I) (w : V) (hw : w ∈ E) : A j w ∈ E := by
      change w ∈ (A i).eigenspace a at hw
      change A j w ∈ (A i).eigenspace a
      rw [Module.End.mem_eigenspace_iff] at hw ⊢
      rw [← Module.End.mul_apply, (hA i j).eq, Module.End.mul_apply, hw, map_smul]
    let B (j : I) : Module.End ℂ E := (A j).restrict (hE j)
    have hB (i j : I) : Commute (B i) (B j) := by
      apply LinearMap.ext
      intro w
      apply Subtype.val_injective
      exact DFunLike.congr_fun (hA i j).eq w.1
    obtain ⟨w,hw,hw'⟩ := ih B hB
    refine ⟨w.1, fun h => hw (Subtype.ext h), fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl | hj
    · exact ⟨a, Module.End.mem_eigenspace_iff.mp w.2⟩
    · obtain ⟨b,hb⟩ := hw' j hj
      exact ⟨b, congrArg Subtype.val hb⟩

variable {G : Type*} [Group G] [Fintype G] (Y : Irrep G)

theorem degree_le_index_of_abelian (H : Subgroup G) [H.Normal] [IsMulCommutative H] :
    Y.d ≤ H.index := by
  classical
  let : Fintype H := Fintype.ofFinite H
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  let A := Y.ρ.comp H.subtype
  have hc (i j : H) : Commute (A i) (A j) := (show Commute i j from mul_comm i j).map A
  obtain ⟨u,hu,h⟩ := common_eigenvector (univ : Finset H) A hc
  let p := QuotientGroup.mk' H
  let s (q : G ⧸ H) := (QuotientGroup.mk'_surjective H q).choose
  have hs (q : G ⧸ H) : p (s q) = q := (QuotientGroup.mk'_surjective H q).choose_spec
  let w (q : G ⧸ H) : Y.V := Y.ρ (s q) u
  let W := Submodule.span ℂ (Set.range w)
  have hstable (g : G) ⦃x : Y.V⦄ (hx : x ∈ W) : Y.ρ g x ∈ W := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨q,rfl⟩
      let q' := p (g*s q)
      have hH : (s q')⁻¹*(g*s q) ∈ H := by
        apply (QuotientGroup.eq_one_iff _).mp
        change p ((s q')⁻¹*(g*s q)) = 1
        rw [map_mul, map_inv, hs]
        exact inv_mul_cancel q'
      let a : H := ⟨(s q')⁻¹*(g*s q),hH⟩
      have he : g*s q = s q' * (a : G) := by simp [a]
      obtain ⟨c,hc⟩ := h a (mem_univ a)
      change Y.ρ (a : G) u = c • u at hc
      change Y.ρ g (Y.ρ (s q) u) ∈ W
      rw [← Module.End.mul_apply, ← map_mul, he, map_mul, Module.End.mul_apply, hc, map_smul]
      exact W.smul_mem c (Submodule.subset_span ⟨q',rfl⟩)
    · rw [map_zero]; exact W.zero_mem
    · intro x y _ _ hx hy; rw [map_add]; exact W.add_mem hx hy
    · intro a x _ hx; rw [map_smul]; exact W.smul_mem a hx
  let P : Subrepresentation Y.ρ := ⟨W,hstable⟩
  have hP : P ≠ ⊥ := by
    intro he
    have hmem : w 1 ∈ W := Submodule.subset_span ⟨1,rfl⟩
    change w 1 ∈ P.toSubmodule at hmem
    rw [he] at hmem
    change w 1 ∈ (⊥ : Submodule ℂ Y.V) at hmem
    have hz : Y.ρ (s 1) u = 0 := by simpa using hmem
    have hh := congrArg (Y.ρ (s 1)⁻¹) hz
    rw [map_zero, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at hh
    exact hu hh
  have htop : P = ⊤ := (eq_bot_or_eq_top P).resolve_left hP
  have hW : W = ⊤ := congrArg Subrepresentation.toSubmodule htop
  have he := finrank_le_of_span_eq_top hW
  rw [← Nat.card_eq_fintype_card] at he
  exact he

theorem degree_le_two_order18 (hn : Fintype.card G = 18) : Y.d ≤ 2 := by
  have hn' : Nat.card G = 18 := (Nat.card_eq_fintype_card).trans hn
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let P : Sylow 3 G := Classical.choice inferInstance
  have hp : Nat.card P = 9 := by rw [P.card_eq_multiplicity, hn']; decide +kernel
  have hi : P.index = 2 := by
    have h := P.1.index_mul_card
    change P.index * Nat.card P = Nat.card G at h
    rw [hp, hn'] at h
    omega
  have hd := P.card_dvd_index
  rw [hi] at hd
  have hs : Nat.card (Sylow 3 G) = 1 := by
    have hm := card_sylow_modEq_one 3 G
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with he | he
    · exact he
    · rw [he] at hm
      contradiction
  have : Subsingleton (Sylow 3 G) := (Nat.card_eq_one_iff_unique.mp hs).1
  let := P.normal_of_subsingleton
  have : IsMulCommutative P.1 := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hp
  simpa only [hi] using Y.degree_le_index_of_abelian P.1

end TotalProduct.Irrep

#print axioms TotalProduct.Irrep.degree_le_index_of_abelian
#print axioms TotalProduct.Irrep.degree_le_two_order18
