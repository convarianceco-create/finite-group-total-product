module

public import Proof.WGPolynomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Monad

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The symmetrized ordered tensor of a homogeneous polynomial and its factorial norm. -/

noncomputable section
open Finset MvPolynomial

namespace TotalProduct.Fock

variable {I G : Type*} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]

private def wordsOf (r : ℕ) (a : I →₀ ℕ) : Finset (Fin r → I) :=
  univ.filter (fun w => Polar.multi w = a)

private theorem degree_multi {r : ℕ} (w : Fin r → I) : (∑ i, Polar.multi w i) = r := by
  simp only [Polar.multi, Finsupp.finsetSum_apply]
  rw [sum_comm]
  simp [Finsupp.single_apply]

private theorem wordsOf_card (r : ℕ) (a : I →₀ ℕ) :
    (wordsOf r a).card = if (∑ i, a i) = r then a.multinomial else 0 := by
  have hw := congrArg (fun p : MvPolynomial I ℂ => p.coeff a)
    (Polar.words (S := MvPolynomial I ℂ) (fun i : I => X i) r)
  simp only [coeff_sum, List.prod_ofFn, word_var, coeff_monomial,
    coeff_sum_X_pow_of_fintype, Finsupp.sum_fintype a (fun _ m => m) (fun _ => rfl)] at hw
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hw
  change ((if (∑ i, a i) = r then a.multinomial else 0 : ℕ) : ℂ) = ((wordsOf r a).card : ℂ) at hw
  exact (Nat.cast_injective (R := ℂ) hw).symm

omit [Fintype I] [DecidableEq I] in
private theorem multinomial_nonzero (a : I →₀ ℕ) : (a.multinomial : ℂ) ≠ 0 := by
  rw [Finsupp.multinomial_eq]
  exact Nat.cast_ne_zero.mpr (Nat.multinomial_pos (s := a.support) (f := a)).ne'

/-- Divide the monomial coefficient evenly among all its ordered words. -/
def polynomialTensor (p : MvPolynomial I ℂ) (r : ℕ) (w : Fin r → I) : ℂ :=
  p.coeff (Polar.multi w) / (Polar.multi w).multinomial

private theorem tensor_base (p : MvPolynomial I ℂ) (r : ℕ) (hp : p.IsHomogeneous r) :
    (∑ w : Fin r → I, monomial (Polar.multi w) (polynomialTensor p r w)) = p := by
  ext a
  simp only [coeff_sum, coeff_monomial, ← sum_filter]
  change (∑ w ∈ wordsOf r a, polynomialTensor p r w) = _
  have h : ∀ w ∈ wordsOf r a, polynomialTensor p r w = p.coeff a / a.multinomial := by
    intro w hw
    rw [polynomialTensor, (mem_filter.mp hw).2]
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul, wordsOf_card]
  by_cases ha : (∑ i, a i) = r
  · rw [ite_eq_left ha]
    field_simp [multinomial_nonzero a]
  · have hz : p.coeff a = 0 := by
      by_contra hne
      apply ha
      rw [← Finsupp.sum_fintype a (fun _ m => m) (fun _ => rfl)]
      exact (hp.degree_eq_sum_deg_support (mem_support_iff.mpr hne)).symm
    simp [ha, hz]

omit [DecidableEq G] in
/-- The symmetric tensor evaluates to the original polynomial at the matrix pencil. -/
theorem poly_polynomialTensor (p : MvPolynomial I ℂ) (r : ℕ) (hp : p.IsHomogeneous r) (L : I → G → ℂ) :
    poly L (polynomialTensor p r) = bind₁ (fun i => ∑ g, C (L i g) * X g) p := by
  let W (i : I) : MvPolynomial G ℂ := ∑ g, C (L i g) * X g
  conv_rhs => rw [← tensor_base p r hp, map_sum]
  unfold poly
  apply sum_congr rfl
  intro w _
  have h : (∏ i, X (w i) : MvPolynomial I ℂ) = monomial (Polar.multi w) 1 := word_var w univ
  change C (polynomialTensor p r w) * ∏ i, W (w i) =
    bind₁ W (monomial (Polar.multi w) (polynomialTensor p r w))
  have hc : C (polynomialTensor p r w) * monomial (Polar.multi w) 1 =
      monomial (Polar.multi w) (polynomialTensor p r w) := by rw [C_mul_monomial, mul_one]
  rw [← hc, ← h, map_mul, map_prod, bind₁_C_right]
  simp only [bind₁_X_right]

/-- The ordered tensor's squared norm is the polynomial's Gaussian squared norm divided by `r!`. -/
theorem polynomialTensor_norm (p : MvPolynomial I ℂ) (r : ℕ) (hp : p.IsHomogeneous r) :
    (r.factorial : ℝ) * (∑ w, ‖polynomialTensor p r w‖^2) =
      ∑ a ∈ p.support, (∏ i, ((a i).factorial : ℝ)) * ‖p.coeff a‖^2 := by
  let U : Finset (I →₀ ℕ) := univ.image (Polar.multi (n := r))
  have hs : p.support ⊆ U := by
    intro a ha
    have hd : (∑ i, a i) = r := by
      rw [← Finsupp.sum_fintype a (fun _ m => m) (fun _ => rfl)]
      exact (hp.degree_eq_sum_deg_support ha).symm
    have hc : 0 < (wordsOf r a).card := by
      rw [wordsOf_card, ite_eq_left hd, Finsupp.multinomial_eq]
      exact Nat.multinomial_pos a.support a
    obtain ⟨w, hw⟩ := card_pos.mp hc
    exact mem_image.mpr ⟨w, mem_univ _, (mem_filter.mp hw).2⟩
  rw [sum_subset hs (fun a _ h => by rw [notMem_support_iff.mp h, norm_zero, zero_pow (by decide), mul_zero])]
  have hpart := sum_fiberwise_of_maps_to (g := Polar.multi (n := r))
    (s := (univ : Finset (Fin r → I))) (t := U) (fun w hw => mem_image_of_mem _ hw)
    (fun w => ‖polynomialTensor p r w‖^2)
  rw [← hpart, mul_sum]
  apply sum_congr rfl
  intro a ha
  obtain ⟨w, _, rfl⟩ := mem_image.mp ha
  let a := Polar.multi w
  change (r.factorial : ℝ) * (∑ z ∈ wordsOf r a, ‖polynomialTensor p r z‖^2) = _
  have h (z : Fin r → I) (hz : z ∈ wordsOf r a) : polynomialTensor p r z = p.coeff a / a.multinomial := by
    rw [polynomialTensor, (mem_filter.mp hz).2]
  have hm : (∏ i, ((a i).factorial : ℝ)) * (a.multinomial : ℝ) = r.factorial := by
    rw [Finsupp.multinomial_eq_of_support_subset (subset_univ a.support)]
    have h := Nat.multinomial_spec (s := univ) (f := fun i => a i)
    rw [degree_multi w] at h
    exact_mod_cast h
  rw [sum_congr rfl (fun z hz => by rw [h z hz]), sum_const, nsmul_eq_mul, wordsOf_card,
    ite_eq_left (degree_multi w), norm_div, Complex.norm_natCast, ← hm]
  have hn : (a.multinomial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.cast_ne_zero.mp (multinomial_nonzero a))
  field_simp
  rfl

end TotalProduct.Fock

namespace TotalProduct.Irrep

open Fock

variable {I G : Type*} [Fintype I] [DecidableEq I] [Group G] [Fintype G] [DecidableEq G]

/-- The contraction bound for a homogeneous polynomial, with its factorial norm. -/
theorem normalized_homogeneous_bound (Y : Irrep G) (u : Y.V) (hu : u ≠ 0) (F : Finset G)
    (hf : ∀ g ∈ F, ∃ z : ℂ, Y.ρ g = z • (1 : Module.End ℂ Y.V))
    (r : ℕ) (hr : r ≤ Fᶜ.card) (b : I → Y.V)
    (hb : ∀ i j, Y.aver (b i) (b j) = if i = j then 1 else 0)
    (p : MvPolynomial (I × I) ℂ) (hp : p.IsHomogeneous r) :
    let m := Fᶜ.card
    let a := (∑ g, Y.overlap u g • MvPolynomial.X g : MvPolynomial G ℂ)
    let P := bind₁ (fun ij => ∑ g, C (Y.entry b ij g) * X g) p
    m.descFactorial r * (‖(P * a^(m-r)).coeff (idx Fᶜ)‖ / (m.factorial : ℝ))^2 ≤
      ((Fintype.card G : ℝ) / Y.d)^r *
        ((∑ e ∈ p.support, (∏ i, ((e i).factorial : ℝ)) * ‖p.coeff e‖^2) / r.factorial) *
        (((Fintype.card G : ℝ) / Y.d - F.card) / m)^(m-r) := by
  dsimp only
  rw [← poly_polynomialTensor p r hp (Y.entry b)]
  have h := Y.normalized_bound u hu F hf r hr b hb (polynomialTensor p r)
  have hn := polynomialTensor_norm p r hp
  have he : (∑ i, ‖polynomialTensor p r i‖ ^ 2) =
      (∑ e ∈ p.support, (∏ i, ((e i).factorial : ℝ)) * ‖p.coeff e‖^2) / r.factorial :=
    (eq_div_iff (by positivity : (r.factorial : ℝ) ≠ 0)).mpr (by rw [mul_comm]; exact hn)
  rw [← he]
  exact h

end TotalProduct.Irrep

#print axioms TotalProduct.Fock.poly_polynomialTensor
#print axioms TotalProduct.Fock.polynomialTensor_norm
#print axioms TotalProduct.Irrep.normalized_homogeneous_bound
