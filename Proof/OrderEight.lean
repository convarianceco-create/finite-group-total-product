module

public import Proof.TensorExclusion

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# An order divisibility obstruction from anticommuting lifts

The centralizer index is even whenever the orbit is closed under negation.
Two nested centralizers then account for two factors of two. The last
centralizer has even order because its representation contains -I.
-/
noncomputable section
namespace TotalProduct.TensorTest
open Representation
open scoped Classical
universe u
section
variable {M : Type*} [AddCommGroup M] [Module ℂ M]

private lemma symmetric_even (s : Finset M) (hn : ∀ x ∈ s, x ≠ 0)
    (hs : ∀ x ∈ s, -x ∈ s) : 2 ∣ s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp
    have hne : -x ≠ x := by
      intro h
      have hzero : (2:ℂ) • x = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h.symm
      exact hn x hx ((smul_eq_zero.mp hzero).resolve_left (by norm_num))
    have hnx : -x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne,hs x hx⟩
    have hlt := (Finset.erase_ssubset hnx).trans (Finset.erase_ssubset hx)
    have ht := ih _ hlt (fun z hz => hn z (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2)
      (fun y hy => by
        simp only [Finset.mem_erase] at hy ⊢
        exact ⟨fun h => hy.2.1 (neg_injective h),
          fun h => hy.1 (neg_eq_iff_eq_neg.mp h), hs y hy.2.2⟩)
    have he := Finset.card_erase_add_one hx
    have he' := Finset.card_erase_add_one hnx
    omega

private lemma orbit_dvd {H : Type*} [Group H] [Finite H] (K : Subgroup H)
    (f : H → M) (h0 : ∀ h, f h ≠ 0)
    (ha : ∃ a : H, ∀ h, f (h*a) = -f h)
    (hk : ∀ h x, f (h*x) = f h ↔ x ∈ K) : 2 * Nat.card K ∣ Nat.card H := by
  let _ := Fintype.ofFinite H
  let s := Finset.univ.image f
  have he : 2 ∣ s.card := by
    obtain ⟨a,h⟩ := ha
    apply symmetric_even
    · intro x hx
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
      exact h0 y
    · intro x hx
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨y*a, Finset.mem_univ _,h y⟩
  have hcard : Nat.card H = s.card * Nat.card K := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_card_image f,
        ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp hm
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    symm
    exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.mulLeft h)
      (fun x => (hk h x).symm))
  rw [hcard]
  exact Nat.mul_dvd_mul he dvd_rfl
end

section
variable {H : Type*} [Group H] {V : Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (ρ : Representation ℂ H V)

private def cen (A : Module.End ℂ V) : Subgroup H where
  carrier := {h | ρ h * A = A * ρ h}
  one_mem' := by change ρ 1 * A = A * ρ 1; simp
  mul_mem' := by
    intro x y hx hy
    change ρ x * A = A * ρ x at hx
    change ρ y * A = A * ρ y at hy
    change ρ (x*y) * A = A * ρ (x*y)
    rw [map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  inv_mem' := by
    intro x hx
    change ρ x * A = A * ρ x at hx
    change ρ x⁻¹ * A = A * ρ x⁻¹
    have he := congrArg (fun y => ρ x⁻¹ * y * ρ x⁻¹) hx
    rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul,
      mul_assoc (ρ x⁻¹) (A * ρ x), mul_assoc A, ← map_mul, mul_inv_cancel,
      map_one, mul_one] at he
    exact he.symm

omit [Nontrivial V] in
private lemma cen_dvd [Finite H] (A : Module.End ℂ V) (h0 : A ≠ 0) (b : H)
    (hb : ρ b * A = -(A * ρ b)) : 2 * Nat.card (cen ρ A) ∣ Nat.card H := by
  let f h := ρ h * A * ρ h⁻¹
  have recover (h x : H) : ρ h⁻¹ * f (h*x) * ρ h = f x := by
    dsimp [f]
    simp only [map_mul, mul_inv_rev, mul_assoc]
    rw [← map_mul ρ h⁻¹ h,inv_mul_cancel,map_one,mul_one,← mul_assoc,
      ← map_mul ρ h⁻¹ h,inv_mul_cancel,map_one,one_mul]
  refine orbit_dvd _ f ?_ ⟨b,?_⟩ ?_
  · intro x hx
    have e := recover x 1
    rw [mul_one,hx,mul_zero,zero_mul] at e
    exact h0 (by simpa [f] using e.symm)
  · intro x
    dsimp [f]
    rw [map_mul, mul_inv_rev, map_mul, mul_assoc (ρ x) (ρ b), hb, mul_neg, neg_mul,
      ← mul_assoc (ρ x), mul_assoc (ρ x * A) (ρ b), ← mul_assoc (ρ b), ← map_mul,
      mul_inv_cancel, map_one, one_mul]
  · intro h x
    change _ ↔ ρ x * A = A * ρ x
    constructor
    · intro he
      have hfx : f x = A := by
        rw [← recover h, he, show ρ h⁻¹ * f h * ρ h = f 1 by simpa using recover h 1]
        simp [f]
      have hu := congrArg (· * ρ x) hfx
      dsimp [f] at hu
      rwa [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at hu
    · intro he
      dsimp [f]
      rw [map_mul, mul_inv_rev, map_mul, mul_assoc (ρ h) (ρ x), he, ← mul_assoc (ρ h),
        mul_assoc (ρ h * A), ← mul_assoc (ρ x), ← map_mul, mul_inv_cancel, map_one, one_mul]

private lemma image_neg_even [Finite H] (c : H) (hc : ρ c = -1) : 2 ∣ Nat.card H := by
  apply dvd_trans (Nat.dvd_mul_right 2 (Nat.card ρ.ker))
  refine orbit_dvd ρ.ker ρ ?_ ⟨c,by intro g; rw [map_mul,hc,mul_neg,mul_one]⟩ ?_
  · intro g hg
    have h : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel,map_one]
    simp [hg] at h
  · intro g x
    rw [map_mul,MonoidHom.mem_ker]
    constructor
    · intro e
      have he := congrArg (ρ g⁻¹ * ·) e
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] at he
    · intro e; rw [e,mul_one]
end

theorem eight_dvd {G : Type u} [Group G] [Fintype G] {X : Irrep G}
    (hx : Tetra X) : 8 ∣ Fintype.card G := by
  obtain ⟨a,b,ha,hb,hc⟩ := hx.2.2
  have he := trace_formula X hx.1 a b
  rw [ha,hb,hc, zero_smul,zero_smul,zero_mul,sub_zero,zero_smul,add_zero,add_zero] at he
  have hne (x : G) : X.ρ x ≠ 0 := by
    intro hz
    have he' : X.ρ x * X.ρ x⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
    simp [hz] at he'
  let S := cen X.ρ (X.ρ a)
  let σ := X.ρ.comp S.subtype
  let T := cen σ (X.ρ b)
  have haS : a ∈ S := rfl
  have hS : 2 * Nat.card S ∣ Nat.card G :=
    cen_dvd X.ρ (X.ρ a) (hne a) b (eq_neg_of_add_eq_zero_right he)
  have hT : 2 * Nat.card T ∣ Nat.card S :=
    cen_dvd σ (X.ρ b) (hne b) ⟨a,haS⟩ (eq_neg_of_add_eq_zero_left he)
  have hm : X.ρ (a*b*a⁻¹*b⁻¹) = -1 := by
    apply comm_negative X hx.1 a b <;> simp [adj,ha,hb,hc]
  let c := a*b*a⁻¹*b⁻¹
  have hs : c ∈ S := by
    change X.ρ c * X.ρ a = X.ρ a * X.ρ c
    unfold c; rw [hm,neg_mul,mul_neg,one_mul,mul_one]
  have ht : (⟨c,hs⟩ : S) ∈ T := by
    change X.ρ c * X.ρ b = X.ρ b * X.ρ c
    unfold c; rw [hm,neg_mul,mul_neg,one_mul,mul_one]
  have ht2 : 2 ∣ Nat.card T := image_neg_even (σ.comp T.subtype) ⟨_,ht⟩ hm
  rw [← Nat.card_eq_fintype_card]
  exact dvd_trans (Nat.mul_dvd_mul (dvd_refl 2)
    (dvd_trans (Nat.mul_dvd_mul (dvd_refl 2) ht2) hT)) hS

end TotalProduct.TensorTest

