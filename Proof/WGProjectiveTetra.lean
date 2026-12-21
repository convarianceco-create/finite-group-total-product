module

public import Proof.WGProjectiveAdjoint

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The projective alternating group on four letters passes the tetrahedral character test. -/
noncomputable section
namespace TotalProduct.TensorTest
open Finset

variable {G : Type*} [Group G] [Fintype G]

private theorem adj_constituent_of_ip_two (X : Irrep G) (hd : X.d = 2)
    (hnorm : ip (adj X.χ) (adj X.χ) = 2) :
    ∃ Y : Irrep G, Y.d = 3 ∧ ∀ g, adj X.χ g = 1 + Y.χ g := by
  classical
  let σ := X.ρ.linHom X.ρ
  have he : σ.character = adj X.χ := by
    funext g
    rw [Representation.char_linHom, mul_comm]
    rfl
  have h4 : σ.character 1 = 4 := by rw [he]; norm_num [adj, hd]
  obtain ⟨ι, fi, R, hr, hdeg⟩ := decomp_four σ h4
  rw [he] at hr
  obtain ⟨j,hj⟩ := find_constituent R hr (triv G) (by rw [adj_ip_triv]; exact one_ne_zero)
  have hdj : (R j).d = 1 := (degree_eq hj).trans triv_degree
  let c (a b : ι) : ℕ := if (R a).χ = (R b).χ then 1 else 0
  have hc : (∑ a, ∑ b, c a b) = 2 := by
    rw [ip_decomp R _ hr] at hnorm
    apply Nat.cast_injective (R := ℂ)
    rw [← show (2 : ℂ) = ↑(2 : ℕ) from Nat.cast_ofNat.symm, ← hnorm, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ip_symm, ip_decomp R _ hr, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [c, ip_orth, eq_comm]
  have hle : Fintype.card ι ≤ 2 := by
    rw [← hc, ← card_univ, card_eq_sum_ones]
    refine sum_le_sum fun a _ => ?_
    have h := single_le_sum (f := c a) (fun _ _ => Nat.zero_le _) (mem_univ a)
    simpa [c] using h
  obtain ⟨i,hi⟩ : ∃ i, i ≠ j := by
    by_contra! hall
    rw [sum_eq_single j (fun i _ hij => (hij (hall i)).elim) (by simp), hdj] at hdeg
    omega
  have hU : (univ : Finset ι) = {i,j} := by
    symm
    apply eq_of_subset_of_card_le (subset_univ _)
    simpa [hi] using hle
  rw [hU, sum_insert (by simpa using hi : i ∉ ({j} : Finset ι)), sum_singleton, hdj] at hdeg
  refine ⟨R i, by omega, fun g => ?_⟩
  rw [← hr, hU, sum_insert (by simpa using hi : i ∉ ({j} : Finset ι)), sum_singleton, hj]
  simp [add_comm]

private abbrev A₄ := alternatingGroup (Fin 4)

private def adjSquare (a : A₄) : ℕ := if a = 1 then 16 else if a^2 = 1 then 0 else 1

private theorem alt_orders : ∀ a : A₄, a^2 = 1 ∨ a^3 = 1 := by decide +kernel

private theorem alt_adj_square_sum : (∑ a : A₄, adjSquare a) = 24 := by decide +kernel

private theorem alt_involutions : ∃ a b : A₄, a ≠ 1 ∧ b ≠ 1 ∧ a*b ≠ 1 ∧
    a^2 = 1 ∧ b^2 = 1 ∧ (a*b)^2 = 1 := by decide +kernel

/-- A degree-two irreducible with projective quotient isomorphic to the alternating group
on four letters satisfies both parts of the tetrahedral test. -/
theorem tetra_of_projective_alternating (X : Irrep G) (hd : X.d = 2)
    (ha : Nonempty ((G ⧸ X.scalarSubgroup) ≃* alternatingGroup (Fin 4))) : Tetra X := by
  classical
  obtain ⟨e⟩ := ha
  let q := QuotientGroup.mk' X.scalarSubgroup
  let p := e.toMonoidHom.comp q
  have hp : Function.Surjective p := e.surjective.comp (QuotientGroup.mk'_surjective _)
  have hpow (g : G) (k : ℕ) : p g ^ k = 1 ↔ q g ^ k = 1 := by
    change e (q g) ^ k = 1 ↔ _
    rw [← map_pow, ← e.map_one, e.injective.eq_iff]
  have hone (g : G) : p g = 1 ↔ q g = 1 := by simpa using hpow g 1
  have hzero (g : G) (hn : p g ≠ 1) (hs : p g ^ 2 = 1) : X.χ g = 0 :=
    trace_zero_of_projective_sq X hd g (fun h => hn ((hone g).mpr h)) ((hpow g 2).mp hs)
  have hweight (g : G) : (adj X.χ g) ^ 2 = (adjSquare (p g) : ℂ) := by
    by_cases h : p g = 1
    · norm_num [adjSquare, h, adj_of_projective_one X hd g ((hone g).mp h)]
    by_cases h₂ : p g ^ 2 = 1
    · simp [adjSquare, h, h₂, adj, hzero g h h₂]
    have h₃ := (alt_orders (p g)).resolve_left h₂
    have hc := adj_of_projective_cube X hd g (fun he => h ((hone g).mpr he)) ((hpow g 3).mp h₃)
    simp [adjSquare, h, h₂, hc]
  let : Fintype p.ker := Fintype.ofFinite _
  have hsum : (∑ g : G, (adjSquare (p g) : ℂ)) =
      (Nat.card p.ker : ℂ) * ∑ a : A₄, (adjSquare a : ℂ) := by
    calc
      _ = ∑ z : Σ a : A₄, {g : G // p g = a}, (adjSquare z.1 : ℂ) :=
        Fintype.sum_equiv (Equiv.sigmaFiberEquiv p).symm _ _ fun g => rfl
      _ = _ := by
        rw [Fintype.sum_sigma, mul_sum]
        refine sum_congr rfl fun a _ => ?_
        have hf : Nat.card {g : G // p g = a} = Nat.card p.ker :=
          Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective hp a)
        simp only [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, hf]
  have hcard : Nat.card G = Nat.card p.ker * 12 := by
    have hc₄ : Nat.card A₄ = 12 := by
      rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
      decide +kernel
    have hc := Subgroup.card_ker_mul_card_range p
    rw [p.range_eq_top_of_surjective hp, Subgroup.card_top, hc₄] at hc
    exact hc.symm
  have hnorm : ip (adj X.χ) (adj X.χ) = 2 := by
    have hInv (g : G) : adj X.χ g⁻¹ = adj X.χ g := by simp [adj, mul_comm]
    unfold ip
    simp_rw [hInv, ← pow_two, hweight]
    rw [hsum, ← Nat.cast_sum, alt_adj_square_sum, hcard, Nat.cast_mul]
    have hK : (Nat.card p.ker : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    field_simp [hK]
    norm_num
  refine ⟨hd, adj_constituent_of_ip_two X hd hnorm, ?_⟩
  obtain ⟨x,y,hx,hy,hxy,hx₂,hy₂,hxy₂⟩ := alt_involutions
  obtain ⟨a, rfl⟩ := hp x
  obtain ⟨b, rfl⟩ := hp y
  exact ⟨a,b,hzero a hx hx₂,hzero b hy hy₂,hzero (a*b)
    (by simpa only [map_mul] using hxy) (by simpa only [map_mul] using hxy₂)⟩

end TotalProduct.TensorTest

#print axioms TotalProduct.TensorTest.tetra_of_projective_alternating

