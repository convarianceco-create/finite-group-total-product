module

public import Proof.WGMaclaurin
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-! A tensor proof of the coefficient contraction from Appendix C.
No choice of ambient group coordinates or invariant inner product is assumed. -/
noncomputable section
open scoped ComplexConjugate
open Finset

namespace TotalProduct.Irrep

variable {G : Type*} [Group G] [Fintype G] (X : Irrep G)

@[instance_reducible] def innerCore : InnerProductSpace.Core ℂ X.V where
  inner u v := X.aver u v
  conj_inner_symm x y := X.aver_symm y x
  re_inner_nonneg x := by
    change 0 ≤ (X.aver x x).re
    rw [X.aver_diag,Complex.ofReal_re]
    positivity
  add_left x y z := by rw [← X.aver_symm z,map_add,map_add,X.aver_symm,X.aver_symm]
  smul_left x y r := by rw [← X.aver_symm y,map_smul,smul_eq_mul,map_mul,X.aver_symm]
  definite x h := by by_contra hn; exact X.aver_ne x hn h

set_option linter.style.haveILetI false in
theorem exists_frame :
    ∃ b : Module.Basis (Fin X.d) ℂ X.V, ∀ i j, X.aver (b i) (b j) = if i=j then 1 else 0 := by
  letI : NormedAddCommGroup X.V := X.innerCore.toNormedAddCommGroup
  letI : InnerProductSpace ℂ X.V := InnerProductSpace.ofCore X.innerCore.toCore
  let b := stdOrthonormalBasis ℂ X.V
  exact ⟨b.toBasis,fun i j => orthonormal_iff_ite.mp b.orthonormal i j⟩

/-- Four-vector orthogonality identity, including the mixed terms. -/
theorem schur_vectors (u v x y : X.V) :
    (∑ g : G, X.aver u (X.ρ g v) * conj (X.aver x (X.ρ g y))) =
    ((Fintype.card G : ℂ) * X.aver y v / X.d) * X.aver u x := by
  have h := congrArg (fun f : Module.End ℂ X.V => X.aver u (f x))
    (X.average_end ((X.aver y).smulRight v))
  simp only [LinearMap.sum_apply,map_sum, Module.End.mul_apply,
    LinearMap.smulRight_apply,map_smul,smul_eq_mul,LinearMap.trace_smulRight,
    LinearMap.smul_apply,Module.End.one_apply] at h
  rw [← h]
  refine sum_congr rfl fun g _ => ?_
  have he := X.aver_invariant y (X.ρ g⁻¹ x) g
  rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply] at he
  rw [aver_symm,he,mul_comm]

def entry {I : Type*} (b : I → X.V) (ij : I × I) (g : G) : ℂ :=
  X.aver (b ij.1) (X.ρ g (b ij.2))

theorem entry_schur {I : Type*} [DecidableEq I] (b : I → X.V)
    (hb : ∀ i j, X.aver (b i) (b j) = if i=j then 1 else 0) (a c : I × I) :
    (∑ g : G, X.entry b a g * conj (X.entry b c g)) =
      if a=c then (Fintype.card G:ℂ)/X.d else 0 := by
  rcases a with ⟨i,j⟩
  rcases c with ⟨k,l⟩
  simp only [entry,schur_vectors,hb,Prod.mk.injEq]
  by_cases h : i=k <;> by_cases e : l=j <;> simp [h,e,Ne.symm]

end TotalProduct.Irrep

namespace TotalProduct.Fock
variable {G I : Type*} [Fintype G] [Fintype I] [DecidableEq I]
variable {r : ℕ}
def substitute (L : I → G → ℂ) (A : (Fin r → I) → ℂ) (x : Fin r → G) : ℂ :=
  ∑ i : Fin r → I, A i * ∏ a, L (i a) (x a)

omit [Fintype I] in
theorem tensor_schur (L : I → G → ℂ) (c : ℂ)
    (h : ∀ i j, ∑ g : G, L i g * conj (L j g) = if i=j then c else 0) (i j : Fin r → I) :
    (∑ x : Fin r → G, (∏ k, L (i k) (x k)) * conj (∏ k, L (j k) (x k))) =
      if i = j then c^r else 0 := by
  simp only [map_prod,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun k g => L (i k) g * conj (L (j k) g))]
  simp only [h]
  by_cases he : i=j
  · simp [he]
  · have neq : ∃ k, i k ≠ j k := by by_contra! h; exact he (funext h)
    obtain ⟨k,hk⟩ := neq
    rw [ite_eq_right he]
    apply prod_eq_zero (mem_univ k)
    simp [hk]

theorem tensor_norm (L : I → G → ℂ) (c : ℝ)
    (h : ∀ i j, ∑ g : G, L i g * conj (L j g) = if i=j then (c:ℂ) else 0)
    (A : (Fin r → I) → ℂ) :
    (∑ x : Fin r → G, ‖substitute L A x‖^2) = c^r * ∑ i, ‖A i‖^2 := by
  apply Complex.ofReal_injective
  have idn (z : ℂ) : (↑(‖z‖^2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp only [Complex.ofReal_sum,idn,Complex.ofReal_mul,Complex.ofReal_pow]
  unfold substitute
  simp only [map_sum,map_mul,sum_mul_sum]
  rw [sum_comm]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  calc
    _ = ∑ j : Fin r → I, A i * conj (A j) *
        (∑ x : Fin r → G, (∏ k, L (i k) (x k)) * conj (∏ k, L (j k) (x k))) := by
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by ring
    _ = _ := by
      simp only [tensor_schur L _ h,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
      ring

variable [DecidableEq G]

/-- The set of length-r words using precisely the prescribed letters. -/
def fibre (r : ℕ) (J : Finset G) : Finset (Fin r → G) :=
  univ.filter (fun x => univ.image x = J)

omit [DecidableEq I] [Fintype I] in
theorem fibre_le (J : Finset G) (hj : J.card = r) :
    (fibre r J).card ≤ r.factorial := by
  have hc : Fintype.card (Fin r) = Fintype.card J := by rw [Fintype.card_fin, Fintype.card_coe,hj]
  have hfact : Fintype.card (Fin r ≃ J) = r.factorial := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hc), Fintype.card_fin]
  let lift : (Fin r ≃ J) → Fin r → G := fun e i => ↑(e i)
  have hsub : fibre r J ⊆ univ.image lift := by
    intro x hx
    have he : univ.image x = J := (mem_filter.mp hx).2
    let f : Fin r → J := fun i => ⟨x i,by rw [← he]; exact mem_image_of_mem _ (mem_univ _)⟩
    have hf : Function.Surjective f := by
      rintro ⟨a,ha⟩
      rw [← he] at ha
      obtain ⟨i,_,hi⟩ := mem_image.mp ha
      exact ⟨i,Subtype.ext hi⟩
    let e := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hf,hc⟩)
    exact mem_image.mpr ⟨e,mem_univ _,rfl⟩
  exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_univ,hfact]))

/-- The coefficient of the square-free monomial indexed by J, in word coordinates. -/
def sqCoeff (f : (Fin r → G) → ℂ) (J : Finset G) : ℂ := ∑ x ∈ fibre r J, f x

omit [DecidableEq I] [Fintype I] in
theorem fibre_cauchy (J : Finset G) (hj : J.card = r) (f : (Fin r → G) → ℂ) :
    ‖sqCoeff f J‖^2 ≤ r.factorial * ∑ x ∈ fibre r J, ‖f x‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (fibre r J) f) 2).trans
  have hh := sum_mul_sq_le_sq_mul_sq (fibre r J) (fun _ => (1:ℝ)) (fun x => ‖f x‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (show ((fibre r J).card:ℝ) ≤ r.factorial by exact_mod_cast fibre_le J hj)
    (sum_nonneg fun _ _ => sq_nonneg _))

/-- Restrict the output to arbitrary square-free coefficients in a letter set S.
For a symmetric tensor A, r! times the sum of its squared entries is exactly the
input Gaussian norm squared, in ordered tensor coordinates. -/
theorem contraction (L : I → G → ℂ) (c : ℝ)
    (h : ∀ i j, ∑ g : G, L i g * conj (L j g) = if i=j then (c:ℂ) else 0)
    (A : (Fin r → I) → ℂ) (S : Finset G) :
    (∑ J ∈ S.powersetCard r, ‖sqCoeff (substitute L A) J‖^2) ≤
      r.factorial * (c^r * ∑ i, ‖A i‖^2) := by
  let f := substitute L A
  rw [← tensor_norm L c h A]
  calc
    _ ≤ ∑ J ∈ S.powersetCard r, (r.factorial:ℝ) * ∑ x ∈ fibre r J, ‖f x‖^2 :=
      sum_le_sum fun J hJ => fibre_cauchy _ (mem_powersetCard.mp hJ).2 _
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hi : (∑ J ∈ S.powersetCard r, ∑ x ∈ fibre r J, ‖f x‖^2) ≤
          ∑ J : Finset G, ∑ x ∈ fibre r J, ‖f x‖^2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _
      exact hi.trans_eq (sum_fiberwise univ (fun x => univ.image x) (fun x => ‖f x‖^2))

end TotalProduct.Fock

namespace TotalProduct.Irrep
open Fock
variable {G I : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
variable (X : Irrep G)

/-- The analytic core of Appendix C before specializing A and evaluating its
squared norm. The product side and the coefficient side both use X.ρ. -/
theorem grouped_bound (u : X.V) (hu : u ≠ 0) (F : Finset G)
    (hf : ∀ g ∈ F, ∃ z : ℂ, X.ρ g = z • (1 : Module.End ℂ X.V))
    (r : ℕ) (hr : r ≤ Fᶜ.card) (b : I → X.V)
    (hb : ∀ i j, X.aver (b i) (b j) = if i=j then 1 else 0)
    (A : (Fin r → I × I) → ℂ) :
    ‖∑ J ∈ Fᶜ.powersetCard r, sqCoeff (substitute (X.entry b) A) J *
        ∏ g ∈ Fᶜ \ J, X.overlap u g‖ ^ 2 ≤
      (r.factorial * (((Fintype.card G:ℝ) / X.d)^r * ∑ i, ‖A i‖^2)) *
       (Fᶜ.card.choose r * (((Fintype.card G:ℝ) / X.d - F.card) / Fᶜ.card) ^ (Fᶜ.card-r)) := by
  have he : ∀ i j, ∑ g : G, X.entry b i g * conj (X.entry b j g) =
      if i=j then (↑((Fintype.card G : ℝ) / X.d) : ℂ) else 0 := by
    simpa only [Complex.ofReal_div,Complex.ofReal_natCast] using X.entry_schur b hb
  have cn := contraction _ _ he A Fᶜ
  have pos : 0 ≤ (Fintype.card G:ℝ) / X.d - F.card := by
    rw [← X.remove_scalar u hu F hf]
    positivity
  exact (X.cauchy_minors u hu F hf r hr _).trans (mul_le_mul_of_nonneg_right cn (by positivity))

end TotalProduct.Irrep
end
