module

public import Proof.WGFock
public import Proof.Polar
public import Mathlib.Algebra.MvPolynomial.Coeff

@[expose] public section

/-! Coordinate contraction stated for actual multivariate polynomial coefficients.
Indices i label matrix entries. Variables X g label group elements. -/

noncomputable section
namespace TotalProduct.Fock

open MvPolynomial Finset
variable {G I : Type*} [Fintype G] [Fintype I] [DecidableEq G]
variable {r : ℕ}

def idx (J : Finset G) : G →₀ ℕ := ∑ g ∈ J, Finsupp.single g 1

/-- The homogeneous degree-r input evaluated at the matrix pencil L. -/
def poly (L : I → G → ℂ) (A : (Fin r → I) → ℂ) : MvPolynomial G ℂ :=
  ∑ i : Fin r → I, C (A i) * ∏ k, ∑ g : G, C (L (i k) g) * X g

omit [Fintype G] [DecidableEq G] in
theorem word_var (x : Fin r → G) (S : Finset (Fin r)) :
    (∏ k ∈ S, X (x k) : MvPolynomial G ℂ) =
      monomial (∑ k ∈ S, Finsupp.single (x k) 1) 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S h ih =>
    rw [prod_insert h,sum_insert h,ih,X,monomial_mul_monomial,one_mul]

omit [Fintype G] in
theorem multi_iff (x : Fin r → G) (J : Finset G) (hj : J.card = r) :
    Polar.multi x = idx J ↔ univ.image x = J := by
  constructor
  · intro e
    have hsub : J ⊆ univ.image x := by
      intro g hg
      by_contra h
      have hx : ∀ k, x k ≠ g := by simpa using h
      have he := DFunLike.congr_fun e g
      simp [Polar.multi,idx,Finsupp.finsetSum_apply,Finsupp.single_apply,hx,hg] at he
    exact (eq_of_subset_of_card_le hsub (card_image_le.trans (by simp [hj]))).symm
  · intro h
    have hi : Set.InjOn x (↑(univ : Finset (Fin r))) :=
      card_image_iff.mp (by rw [h,hj,card_univ,Fintype.card_fin])
    rw [← h,idx,sum_image hi]
    rfl

theorem coeff_poly (L : I → G → ℂ) (A : (Fin r → I) → ℂ) (J : Finset G) (hj : J.card = r) :
    (poly L A).coeff (idx J) = sqCoeff (substitute L A) J := by
  have he (i : Fin r → I) :
      (∏ k, ∑ g : G, C (L (i k) g) * X g) =
      ∑ x : Fin r → G, C (∏ k, L (i k) (x k)) * monomial (Polar.multi x) 1 := by
    rw [Fintype.prod_sum (fun k g => C (L (i k) g) * X g)]
    exact sum_congr rfl fun x _ => by rw [prod_mul_distrib,← map_prod,word_var];rfl
  rw [poly,coeff_sum]
  simp only [he,coeff_C_mul,coeff_sum,coeff_monomial,mul_ite,mul_zero,mul_one,mul_sum]
  unfold sqCoeff fibre substitute
  rw [sum_filter, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [multi_iff _ _ hj]
  split <;> simp [*]

omit [Fintype G] in
theorem idx_apply (J : Finset G) (x : G) : idx J x = if x ∈ J then 1 else 0 := by
  simp [idx,Finsupp.finsetSum_apply,Finsupp.single_apply]

omit [Fintype G] in
theorem idx_support (J : Finset G) : (idx J).support = J := by
  ext x; simp [Finsupp.mem_support_iff,idx_apply]

omit [Fintype G] in
theorem coeff_bipartition (p q : MvPolynomial G ℂ) (S : Finset G) :
    (p*q).coeff (idx S) = ∑ J ∈ S.powerset, p.coeff (idx J) * q.coeff (idx (S \ J)) := by
  rw [coeff_mul]
  symm
  apply sum_bij (fun J _ => (idx J,idx (S \ J)))
  · intro J hJ
    have h := mem_powerset.mp hJ
    rw [mem_antidiagonal]
    ext x
    simp only [Finsupp.add_apply,idx_apply,mem_sdiff]
    by_cases hj : x ∈ J
    · simp [hj,h hj]
    simp [hj]
  · intro J _ K _ h
    have e := congrArg (fun a : (G →₀ ℕ) × (G →₀ ℕ) => a.1.support) h
    simpa only [idx_support] using e
  · rintro ⟨a,b⟩ hb
    have he : a+b=idx S := mem_antidiagonal.mp hb
    have hu (x : G) : a x + b x = if x ∈ S then 1 else 0 :=
      (congrArg (fun f : G →₀ ℕ => f x) he).trans (idx_apply _ _)
    refine ⟨a.support,mem_powerset.mpr ?_,Prod.ext ?_ ?_⟩
    · intro x hx
      have := hu x
      rw [Finsupp.mem_support_iff] at hx
      split at this <;> first | assumption | omega
    · change idx a.support = a
      ext x
      have := hu x
      simp only [idx_apply,Finsupp.mem_support_iff]
      grind
    · change idx (S \ a.support) = b
      ext x
      have := hu x
      simp only [idx_apply,mem_sdiff,Finsupp.mem_support_iff]
      grind
  · intros; rfl

theorem coeff_linear (w : G → ℂ) (m : ℕ) (S : Finset G) :
    ((∑ g : G, w g • X g : MvPolynomial G ℂ)^m).coeff (idx S) =
    if S.card=m then (m.factorial:ℂ) * ∏ g ∈ S, w g else 0 := by
  rw [coeff_linearCombination_X_pow_of_fintype,Finsupp.multinomial_eq,
    Finsupp.sum,Finsupp.prod,idx_support,Nat.multinomial]
  have he : ∀ g ∈ S, idx S g = 1 := fun g hg => (idx_apply S g).trans (ite_eq_left hg)
  have hsum : ∑ g ∈ S, idx S g = S.card :=
    (sum_congr rfl he).trans (by simp)
  have hfac : ∏ g ∈ S, (idx S g).factorial = 1 :=
    prod_eq_one fun g hg => by rw [he _ hg]; rfl
  have hp : ∏ g ∈ S, w g ^ idx S g = ∏ g ∈ S, w g :=
    prod_congr rfl fun g hg => by rw [he _ hg,pow_one]
  rw [hsum,hfac,Nat.div_one,hp]
  split <;> simp [*]

theorem coeff_grouped (L : I → G → ℂ) (A : (Fin r → I) → ℂ)
    (w : G → ℂ) (S : Finset G) (hr : r ≤ S.card) :
    (poly L A * (∑ g : G, w g • X g : MvPolynomial G ℂ)^(S.card-r)).coeff (idx S) =
    ((S.card-r).factorial:ℂ) *
      ∑ J ∈ S.powersetCard r, sqCoeff (substitute L A) J * ∏ g ∈ S \ J, w g := by
  rw [coeff_bipartition,← sum_subset (s₁:=S.powersetCard r)
    (fun J hJ => mem_powerset.mpr (mem_powersetCard.mp hJ).1),mul_sum]
  · apply sum_congr rfl
    intro J hJ
    obtain ⟨hj,hc⟩ := mem_powersetCard.mp hJ
    rw [coeff_poly _ _ J hc,coeff_linear,ite_eq_left (by rw [card_sdiff_of_subset hj,hc])]
    ring
  · intro J hJ hne
    have hs := mem_powerset.mp hJ
    have hc := card_le_card hs
    have hj : J.card ≠ r := fun h => hne (mem_powersetCard.mpr ⟨hs,h⟩)
    rw [coeff_linear,ite_eq_right (by rw [card_sdiff_of_subset hs];omega),mul_zero]

end TotalProduct.Fock

namespace TotalProduct.Irrep
open Fock
variable {G I : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
variable (X : Irrep G)

/-- Appendix C's bound in polynomial form. Here m is the number of retained
letters, and the ordered tensor A is an arbitrary homogeneous input. -/
theorem coefficient_bound (u : X.V) (hu : u ≠ 0) (F : Finset G)
    (hf : ∀ g ∈ F, ∃ z : ℂ, X.ρ g = z • (1 : Module.End ℂ X.V))
    (r : ℕ) (hr : r ≤ Fᶜ.card) (b : I → X.V)
    (hb : ∀ i j, X.aver (b i) (b j) = if i=j then 1 else 0)
    (A : (Fin r → I × I) → ℂ) :
    let m := Fᶜ.card
    let a := (∑ g, X.overlap u g • MvPolynomial.X g : MvPolynomial G ℂ)
    ‖(poly (X.entry b) A * a^(m-r)).coeff (idx Fᶜ)‖ ^ 2 ≤
      ((m-r).factorial:ℝ)^2 *
       ((r.factorial * (((Fintype.card G:ℝ) / X.d)^r * ∑ i, ‖A i‖^2)) *
        (m.choose r * (((Fintype.card G:ℝ) / X.d - F.card) / m) ^ (m-r))) := by
  dsimp only
  rw [coeff_grouped _ _ _ _ hr,norm_mul,Complex.norm_natCast,mul_pow]
  exact mul_le_mul_of_nonneg_left (X.grouped_bound u hu F hf r hr b hb A) (sq_nonneg _)

/-- Exact normalization by m!. The sum of squared entries of the ordered
tensor A takes the role of F in Appendix C; the falling factorial is moved
to the left so no positivity premise on m is needed. -/
theorem normalized_bound (u : X.V) (hu : u ≠ 0) (F : Finset G)
    (hf : ∀ g ∈ F, ∃ z : ℂ, X.ρ g = z • (1 : Module.End ℂ X.V))
    (r : ℕ) (hr : r ≤ Fᶜ.card) (b : I → X.V)
    (hb : ∀ i j, X.aver (b i) (b j) = if i=j then 1 else 0)
    (A : (Fin r → I × I) → ℂ) :
    let m := Fᶜ.card
    let a := (∑ g, X.overlap u g • MvPolynomial.X g : MvPolynomial G ℂ)
    m.descFactorial r *
       (‖(poly (X.entry b) A * a^(m-r)).coeff (idx Fᶜ)‖ / (m.factorial:ℝ)) ^ 2 ≤
      ((Fintype.card G:ℝ) / X.d)^r * (∑ i, ‖A i‖^2) *
        (((Fintype.card G:ℝ) / X.d - F.card) / m) ^ (m-r) := by
  let m := Fᶜ.card
  have h1 : ((m-r).factorial : ℝ) * m.descFactorial r = m.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial hr
  have h2 : (m.choose r : ℝ) * r.factorial * (m-r).factorial = m.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr
  have norm (a b : ℝ) :
      (m.descFactorial r : ℝ) * (((m-r).factorial:ℝ)^2 * ((r.factorial*a) * (m.choose r*b))) =
        a*b*(m.factorial:ℝ)^2 := by
    calc
      _ = a*b * (((m-r).factorial:ℝ) * m.descFactorial r) *
          ((m.choose r : ℝ) * r.factorial * (m-r).factorial) := by ring
      _ = _ := by rw [h1,h2]; ring
  dsimp only
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (X.coefficient_bound u hu F hf r hr b hb A)
    (show (0:ℝ) ≤ m.descFactorial r by positivity)).trans_eq (norm _ _)

omit [Fintype I] [DecidableEq G] in
theorem overlap_eq_entry (b : I → X.V)
    (hb : ∀ i j, X.aver (b i) (b j) = if i=j then 1 else 0) (k : I) :
    X.overlap (b k) = X.entry b (k,k) := by
  funext g
  simp [overlap, cov, entry,hb]

end TotalProduct.Irrep
end
