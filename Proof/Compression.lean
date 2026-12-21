module

public import Proof.DegreeTwo

@[expose] public section

/-!
# Compressing repeated projective matrices

If every labelled matrix is a scalar multiple of a letter in a smaller
alphabet, the exact sum of traces over labelled orders is a coefficient
in the smaller alphabet. Fibre factorials restore the original labellings.
-/

noncomputable section
namespace Polar
open TotalProduct

variable {G K : Type*} [Fintype G] [Fintype K] [DecidableEq G] [DecidableEq K]

def profile (f : G → K) : K →₀ ℕ :=
  ∑ g, Finsupp.single (f g) 1

omit [Fintype K] [DecidableEq G] in
theorem profile_apply (f : G → K) (k : K) :
    profile f k = Fintype.card {g : G // f g = k} := by
  rw [profile, Finsupp.finsetSum_apply, Fintype.card_subtype]
  simp only [Finsupp.single_apply, Finset.sum_boole, Nat.cast_id]

/-- An ordering with a given projected word is a choice of bijection in each fibre. -/
def liftEquiv (f : G → K) (w : Fin (Fintype.card G) → K) :
    {e : Ordering G // f ∘ e = w} ≃
      ((k : K) → {i // w i = k} ≃ {g // f g = k}) := by
  let T : {e : Ordering G // f ∘ e = w} →
      ((k : K) → {i // w i = k} ≃ {g // f g = k}) :=
    fun e k => e.val.subtypeEquiv (fun i => by rw [← congrFun e.property i]; rfl)
  apply Equiv.ofBijective T
  constructor
  · intro e e' h
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact congrArg Subtype.val
      (congrArg (fun t => t (w i) ⟨i,rfl⟩) h)
  · intro u
    let a : Fin (Fintype.card G) → G := fun i => (u (w i) ⟨i,rfl⟩).val
    have aux (i : Fin (Fintype.card G)) (k : K) (h : w i = k) :
        a i = (u k ⟨i,h⟩).val := by
      subst k
      rfl
    have hs : Function.Surjective a := by
      intro g
      let x := (u (f g)).symm ⟨g,rfl⟩
      refine ⟨x.val, (aux _ _ x.property).trans ?_⟩
      exact congrArg Subtype.val ((u (f g)).apply_symm_apply ⟨g,rfl⟩)
    let e := Equiv.ofBijective a
      ((Fintype.bijective_iff_surjective_and_card a).mpr ⟨hs, Fintype.card_fin _⟩)
    have he : f ∘ e = w := funext fun i => (u (w i) ⟨i,rfl⟩).property
    refine ⟨⟨e,he⟩, ?_⟩
    funext k
    exact Equiv.ext (fun x => Subtype.ext (aux x.val k x.property))

theorem card_lifts (f : G → K) (w : Fin (Fintype.card G) → K) :
    Fintype.card {e : Ordering G // f ∘ e = w} =
      if multi w = profile f then ∏ k, (profile f k).factorial else 0 := by
  split
  · rename_i hw
    rw [Fintype.card_congr (liftEquiv f w), Fintype.card_pi]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hk : Fintype.card {i // w i = k} = Fintype.card {g // f g = k} := by
      rw [← profile_apply, ← profile_apply]
      exact DFunLike.congr_fun hw k
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hk), hk, profile_apply]
  · rename_i hw
    refine Fintype.card_eq_zero_iff.mpr ⟨fun e => hw ?_⟩
    rw [← e.property]
    exact e.val.sum_comp (fun g => Finsupp.single (f g) 1)

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

theorem sum_lifts (f : G → K) (F : (Fin (Fintype.card G) → K) → R) :
    (∑ e : Ordering G, F (f ∘ e)) =
    (∏ k, ((profile f k).factorial : R)) *
      ∑ w, if multi w = profile f then F w else 0 := by
  rw [← Fintype.sum_fiberwise' (fun e : Ordering G => f ∘ e) F, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_lifts]
  split <;> simp [Nat.cast_prod]

omit [Fintype G] [DecidableEq G] [Fintype K] [DecidableEq K] in
theorem scaled_word (A : K → Matrix ι ι R) (f : G → K) (c : G → R) {n : ℕ}
    (w : Fin n → G) :
    (List.ofFn (fun i => c (w i) • A (f (w i)))).prod =
      (∏ i, c (w i)) • (List.ofFn (fun i => A (f (w i)))).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ,
      ih (fun i => w i.succ), smul_mul_assoc, mul_smul_comm, smul_smul]

@[simp] theorem profile_fst {D : Type*} [Fintype D] (k : K) :
    profile (Prod.fst : K × D → K) k = Fintype.card D := by
  simp [profile, Fintype.sum_prod_type, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem sum_trace_compressed_matrix (M : G → Matrix ι ι R)
    (f : G → K) (c : G → R) (A : K → Matrix ι ι R)
    (h : ∀ g, M g = c g • A (f g)) :
    (∑ e : Ordering G, Matrix.trace (List.ofFn (fun i => M (e i))).prod) =
      (∏ g, c g) * (∏ k, ((profile f k).factorial : R)) *
        (Matrix.trace (pencil A ^ Fintype.card G)).coeff (profile f) := by
  let F := fun w : Fin (Fintype.card G) → K =>
    Matrix.trace (List.ofFn (fun i => A (w i))).prod
  have hT (e : Ordering G) : Matrix.trace (List.ofFn (fun i => M (e i))).prod = (∏ g, c g) * F (f ∘ e) := by
    simp only [h]
    rw [scaled_word A f c (fun i => e i), e.prod_comp, Matrix.trace_smul, smul_eq_mul]
    rfl
  simp_rw [hT]
  rw [← Finset.mul_sum, sum_lifts, mul_assoc]
  rw [pencil, words, Matrix.trace_sum, MvPolynomial.coeff_sum]
  simp_rw [trace_word, MvPolynomial.coeff_monomial]
  rfl

theorem sum_trace_compressed [Group G] (ρ : G →* Matrix ι ι R)
    (f : G → K) (c : G → R) (A : K → Matrix ι ι R)
    (h : ∀ g, ρ g = c g • A (f g)) :
    (∑ e : Ordering G, Matrix.trace (ρ (outcome e))) =
      (∏ g, c g) * (∏ k, ((profile f k).factorial : R)) *
        (Matrix.trace (pencil A ^ Fintype.card G)).coeff (profile f) := by
  simp only [outcome, map_list_prod, List.map_ofFn, Function.comp_def]
  exact sum_trace_compressed_matrix ρ f c A h

theorem sum_trace_compressed_two [Group G] (ρ : G →* Matrix (Fin 2) (Fin 2) R)
    (f : G → K) (c : G → R) (A : K → Matrix (Fin 2) (Fin 2) R)
    (h : ∀ g, ρ g = c g • A (f g)) :
    (∑ e : Ordering G, Matrix.trace (ρ (outcome e))) =
      (∏ g, c g) * (∏ k, ((profile f k).factorial : R)) *
      (2 * balanced2 (pencil A) (Fintype.card G) -
        (pencil A).trace * balanced2 (pencil A) (Fintype.card G - 1)).coeff (profile f) := by
  rw [sum_trace_compressed ρ f c A h, trace_pow_balanced2 _ Fintype.card_pos]

end Polar
#print axioms Polar.sum_trace_compressed_matrix
#print axioms Polar.sum_trace_compressed
#print axioms Polar.sum_trace_compressed_two
