module

public import Proof.OrderEight
public import Mathlib.RingTheory.Polynomial.RationalRoot

@[expose] public section

/-!
# Divisibility of complex irreducible degrees

The character-weighted sum of matrices acts by |G|/d. The submodule
spanned by the character values over the algebraic integers is finite,
nonzero and stable under this scalar, by the same convolution identity.
-/
noncomputable section
namespace TotalProduct
open Representation
open scoped Classical
universe u
variable {G : Type u} [Group G] [Fintype G]

theorem Irrep.central_sum (X : Irrep G) :
    (∑ g, X.χ g⁻¹ • X.ρ g) =
      ((Fintype.card G : ℂ) / X.d) • (1 : Module.End ℂ X.V) := by
  let T : X.ρ.IntertwiningMap X.ρ := {
    toLinearMap := ∑ g, X.χ g⁻¹ • X.ρ g
    isIntertwining' := fun h => by
      change (∑ g, X.χ g⁻¹ • X.ρ g) * X.ρ h = X.ρ h * (∑ g, X.χ g⁻¹ • X.ρ g)
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Fintype.sum_equiv (MulAut.conj h⁻¹).toEquiv _ _ ?_
      intro g
      change _ = X.ρ h * (X.χ (h⁻¹ * g * (h⁻¹)⁻¹)⁻¹ • X.ρ (h⁻¹ * g * (h⁻¹)⁻¹))
      rw [smul_mul_assoc, mul_smul_comm, ← map_mul, ← map_mul, ← mul_assoc,
        ← mul_assoc, mul_inv_cancel, one_mul]
      have hh : (h⁻¹ * g * (h⁻¹)⁻¹)⁻¹ = h⁻¹ * g⁻¹ * (h⁻¹)⁻¹ := by group
      rw [hh,show X.χ (h⁻¹ * g⁻¹ * (h⁻¹)⁻¹) = X.χ g⁻¹ from
        X.ρ.char_conj g⁻¹ h⁻¹,inv_inv] }
  obtain ⟨z,hz⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := X.ρ)).2 T
  have hs : z • (1 : Module.End ℂ X.V) = ∑ g, X.χ g⁻¹ • X.ρ g :=
    congrArg Representation.IntertwiningMap.toLinearMap hz
  have htr := congrArg (LinearMap.trace ℂ X.V) hs
  simp only [map_smul,LinearMap.trace_one,smul_eq_mul,map_sum] at htr
  change z * (X.d : ℂ) = ∑ g, X.χ g⁻¹ * X.χ g at htr
  have hi : TensorTest.ip X.χ X.χ = 1 := by simp [TensorTest.ip_orth]
  unfold TensorTest.ip at hi
  rw [Nat.card_eq_fintype_card] at hi
  have hc := congrArg ((Fintype.card G : ℂ) * ·) hi
  rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Fintype.card_pos (α := G)).ne'),
      mul_one] at hc
  simp_rw [mul_comm (X.χ _⁻¹)] at htr
  have hd : (X.d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr X.d_pos.ne'
  rw [← hs, ← (eq_div_iff hd).mpr (htr.trans hc)]

theorem Irrep.char_convolve (X : Irrep G) (x : G) :
    ((Fintype.card G : ℂ) / X.d) * X.χ x = ∑ g, X.χ g⁻¹ * X.χ (g*x) := by
  have e := congrArg (fun F => LinearMap.trace ℂ X.V (F * X.ρ x)) X.central_sum.symm
  rw [Finset.sum_mul, smul_mul_assoc, one_mul, map_smul, smul_eq_mul, map_sum] at e
  simpa only [smul_mul_assoc, map_smul, smul_eq_mul, map_mul, Irrep.χ, Representation.character]
    using e

theorem Irrep.card_div_degree_integral (X : Irrep G) :
    IsIntegral ℤ ((Fintype.card G : ℂ) / X.d) := by
  let A := integralClosure ℤ ℂ
  let M := Submodule.span A (Set.range X.χ)
  have hgen (x : G) : X.χ x ∈ M := Submodule.subset_span (Set.mem_range_self _)
  have hn : M ≠ ⊥ := by
    intro he
    have h := hgen 1
    rw [he, Submodule.mem_bot, X.χ_one] at h
    exact Nat.cast_ne_zero.mpr X.d_pos.ne' h
  have hfg : M.FG := Submodule.fg_span (Set.finite_range _)
  apply isIntegral_trans (A := A)
  apply isIntegral_of_smul_mem_submodule M hn hfg
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    rw [smul_eq_mul, X.char_convolve]
    apply M.sum_mem
    intro a _
    exact M.smul_mem (⟨X.χ a⁻¹, X.ρ.isIntegral_character a⁻¹⟩ : A) (hgen (a*g))
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact M.add_mem hx hy
  | smul a x _ hx => rw [smul_comm]; exact M.smul_mem a hx

theorem Irrep.degree_dvd (X : Irrep G) : X.d ∣ Fintype.card G := by
  obtain ⟨m,hm⟩ := X.card_div_degree_integral.mem_range_ratCast_iff.mp
    ⟨(Fintype.card G : ℚ)/X.d,by push_cast; rfl⟩
  have hd : (X.d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr X.d_pos.ne'
  have he : (m:ℂ) * X.d = Fintype.card G := (eq_div_iff hd).mp hm
  have hh : m * (X.d : ℤ) = (Fintype.card G : ℤ) := by exact_mod_cast he
  exact Int.natCast_dvd_natCast.mp ⟨m, by rw [mul_comm, hh]⟩

theorem TensorTest.tetra_dvd {X : Irrep G} (hx : TensorTest.Tetra X) :
    24 ∣ Fintype.card G := by
  obtain ⟨τ,hd,_⟩ := hx.2.1
  have h := τ.degree_dvd
  rw [hd] at h
  have he := TensorTest.eight_dvd hx
  omega

end TotalProduct

