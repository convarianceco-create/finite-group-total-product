module

public import Proof.Multiplicity
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# A character test for exclusion of degree two from a tensor product

Suppose X has degree two and its endomorphism character is the sum of
the trivial character and an irreducible character of degree three.
If X has three zeroes a,b,ab, tensoring with X cannot send a degree-two
irreducible into another degree-two irreducible. The proof uses just
orthogonality, the two-by-two trace identity and the commutator of a,b.
-/
noncomputable section
namespace TotalProduct
open Representation
open scoped Classical
universe u
variable {G : Type u} [Group G] [Fintype G]

namespace TensorTest

def ip (f g : G → ℂ) := (Nat.card G : ℂ)⁻¹ * ∑ x : G, f x * g x⁻¹

lemma ip_orth (X Y : Irrep G) : ip X.χ Y.χ = if X.χ = Y.χ then 1 else 0 := by
  let _ := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne' : (Nat.card G : ℂ) ≠ 0)
  have h := Representation.char_orthonormal X.ρ Y.ρ
  by_cases e : X.χ = Y.χ
  · have ee := (Irrep.equiv_iff_χ_eq Y X).mpr e.symm
    rw [ite_eq_left e]
    rw [ite_eq_left ee] at h
    exact h
  · have ee : ¬Nonempty (Representation.Equiv Y.ρ X.ρ) :=
      fun he => e ((Irrep.equiv_iff_χ_eq _ _).mp he).symm
    rw [ite_eq_right e]
    rw [ite_eq_right ee] at h
    exact h

lemma ip_symm (f g : G → ℂ) : ip f g = ip g f := by
  unfold ip
  congr 1
  exact Fintype.sum_equiv (Equiv.inv G) _ _ (by intro x; simp [mul_comm])

lemma ip_decomp {ι : Type} [Fintype ι] (R : ι → Irrep G) (f : G → ℂ)
    (h : ∀ g, ∑ i, (R i).χ g = f g) (g : G → ℂ) :
    ip f g = ∑ i, ip (R i).χ g := by
  unfold ip
  simp_rw [← h, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]

lemma find_constituent {ι : Type} [Fintype ι] (R : ι → Irrep G) {f : G → ℂ}
    (h : ∀ g, ∑ i, (R i).χ g = f g) (Y : Irrep G) (hne : ip f Y.χ ≠ 0) :
    ∃ i, (R i).χ = Y.χ := by
  by_contra! hh
  apply hne
  rw [ip_decomp R f h]
  apply Finset.sum_eq_zero
  intro i _
  rw [ip_orth, ite_eq_right (hh i)]

omit [Fintype G] in
lemma degree_eq {X Y : Irrep G} (h : X.χ = Y.χ) : X.d = Y.d := by
  have hh := congrFun h 1
  simpa only [Irrep.χ_one, Nat.cast_inj] using hh

lemma decomp_four {V : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (h : ρ.character 1 = 4) :
    ∃ (ι : Type) (_ : Fintype ι) (R : ι → Irrep G),
      (∀ g, ∑ i, (R i).χ g = ρ.character g) ∧ (∑ i, (R i).d) = 4 := by
  rw [Representation.char_one] at h
  have ef : Module.finrank ℂ V = 4 := by exact_mod_cast h
  have : Nontrivial V := Module.finrank_pos_iff.mp (by rw [ef]; decide : 0 < Module.finrank ℂ V)
  obtain ⟨ι,fi,R,hr⟩ := char_decomp 4 V ef ρ
  refine ⟨ι,fi,R,hr,?_⟩
  have he := hr 1
  simp only [Irrep.χ_one, Representation.char_one, ef] at he
  exact_mod_cast he

/-- A character of degree four containing a degree-two constituent cannot have norm one. -/
lemma norm_ne_one {V : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (h : ρ.character 1 = 4)
    (Y : Irrep G) (hy : Y.d = 2) (hp : ip ρ.character Y.χ ≠ 0) :
    ip ρ.character ρ.character ≠ 1 := by
  obtain ⟨ι,fi,R,hr,hd⟩ := decomp_four ρ h
  obtain ⟨i,hi⟩ := find_constituent R hr Y hp
  intro eq
  let c (a b : ι) := if (R a).χ = (R b).χ then (1:ℕ) else 0
  have hc : (∑ a, ∑ b, c a b) = 1 := by
    rw [ip_decomp R _ hr] at eq
    apply Nat.cast_injective (R := ℂ)
    rw [← show (1:ℂ) = ↑(1:ℕ) from Nat.cast_one.symm, ← eq, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ip_symm, ip_decomp R _ hr, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [c, ip_orth, eq_comm]
  have hl : Fintype.card ι ≤ 1 := by
    rw [← hc, ← Finset.card_univ, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun a _ => ?_
    have t := Finset.single_le_sum (f := c a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    simpa [c] using t
  have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hl
  rw [Finset.sum_eq_single i (fun j _ ne => (ne (Subsingleton.elim _ _)).elim)
    (by simp), degree_eq hi, hy] at hd
  contradiction

def triv (G : Type u) [Group G] : Irrep G where
  V := ULift.{u} ℂ
  ρ := Representation.trivial ℂ G (ULift.{u} ℂ)
  irr := by
    let σ := Representation.trivial ℂ G (ULift.{u} ℂ)
    have : Nontrivial (Subrepresentation σ) :=
      ⟨⊥, ⊤, fun he => (bot_ne_top : (⊥ : Submodule ℂ (ULift.{u} ℂ)) ≠ ⊤)
         (congrArg Subrepresentation.toSubmodule he)⟩
    constructor
    intro P
    by_cases ht : P.toSubmodule = ⊤
    · exact Or.inr (Subrepresentation.toSubmodule_injective ht)
    left
    apply Subrepresentation.toSubmodule_injective
    by_contra h
    have : Nontrivial P.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr h
    have hl := Submodule.finrank_lt ht
    have hp := Module.finrank_pos (R := ℂ) (M := P.toSubmodule)
    have hf : Module.finrank ℂ (ULift.{u} ℂ) = 1 := by simp
    rw [hf] at hl
    exact (Nat.not_lt_of_ge hp) hl

omit [Fintype G] in
@[simp] lemma triv_degree : (triv G).d = 1 := by
  change Module.finrank ℂ (ULift.{u} ℂ) = 1
  simp

omit [Fintype G] in
@[simp] lemma triv_char (g : G) : (triv G).χ g = 1 := by
  have he := (triv G).χ_one
  rw [triv_degree, Nat.cast_one] at he
  exact he

def adj (f : G → ℂ) : G → ℂ := fun g => f g * f g⁻¹

lemma adj_ip_triv (Y : Irrep G) : ip (adj Y.χ) (triv G).χ = 1 := by
  simpa only [ip, adj, triv_char, mul_one, ite_true] using ip_orth Y Y

lemma three_constituent (Y τ : Irrep G) (hy : Y.d = 2) (ht : τ.d = 3)
    (hne : ip (adj Y.χ) τ.χ ≠ 0) : ∀ g, adj Y.χ g = 1 + τ.χ g := by
  let σ := Y.ρ.linHom Y.ρ
  have he : σ.character = adj Y.χ := by
    funext g
    rw [Representation.char_linHom, mul_comm]
    rfl
  have h4 : σ.character 1 = 4 := by
    rw [he]
    simp [adj, hy]
    norm_num
  obtain ⟨ι,fi,R,hr,hd⟩ := decomp_four σ h4
  rw [he] at hr
  obtain ⟨i,hi⟩ := find_constituent R hr τ hne
  obtain ⟨j,hj⟩ := find_constituent R hr (triv G) (by rw [adj_ip_triv]; exact one_ne_zero)
  have hdi : (R i).d = 3 := (degree_eq hi).trans ht
  have hdj : (R j).d = 1 := (degree_eq hj).trans triv_degree
  have hneq : i ≠ j := fun e => by rw [e,hdj] at hdi; contradiction
  have hu : Finset.univ = ({i,j} : Finset ι) := by
    ext k
    by_cases hk : k ∈ ({i,j} : Finset ι)
    · simp [hk]
    have hh := Finset.sum_le_univ_sum_of_nonneg
      (s := insert k ({i,j} : Finset ι)) (f := fun a => (R a).d) (fun _ => Nat.zero_le _)
    rw [hd, Finset.sum_insert hk, Finset.sum_insert (by simpa using hneq : i ∉ ({j} : Finset ι)),
      Finset.sum_singleton, hdi,hdj] at hh
    have := (R k).d_pos
    omega
  intro g
  rw [← hr, hu]
  simp [hneq, hi, hj, add_comm]

lemma adj_leak {V : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hd : ρ.character 1 = 2)
    (Y Z τ : Irrep G) (hy : Y.d = 2) (hz : Z.d = 2) (ht : τ.d = 3)
    (hadj : ∀ g, adj ρ.character g = 1 + τ.χ g)
    (hne : ip (ρ.tprod Y.ρ).character Z.χ ≠ 0) :
    ∀ g, adj Y.χ g = 1 + τ.χ g := by
  have h4 : (ρ.tprod Y.ρ).character 1 = 4 := by
    rw [Representation.char_tensor, Pi.mul_apply, hd]
    change _ * Y.χ 1 = _
    rw [Y.χ_one, hy]
    norm_num
  have hn := norm_ne_one _ h4 Z hz hne
  apply three_constituent Y τ hy ht
  intro he
  apply hn
  calc
    _ = ip (adj Y.χ) (triv G).χ + ip τ.χ (adj Y.χ) := by
      unfold ip
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun g _ => ?_
      have eq : ρ.character g * ρ.character g⁻¹ = 1 + τ.χ g := hadj g
      rw [Representation.char_tensor, Pi.mul_apply, Pi.mul_apply, triv_char]
      simp only [adj, Irrep.χ, inv_inv]
      rw [show τ.ρ.character g = ρ.character g * ρ.character g⁻¹ - 1 by
        rw [eq]; change _ = 1 + τ.ρ.character g - 1; ring]
      ring
    _ = 1 := by rw [adj_ip_triv, ip_symm τ.χ, he, add_zero]

omit [Fintype G] in
lemma mat2 (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    A * B + B * A = A.trace • B + B.trace • A +
      ((A*B).trace - A.trace*B.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

omit [Fintype G] in
lemma trace_formula (X : Irrep G) (hx : X.d = 2) (a b : G) :
    X.ρ a * X.ρ b + X.ρ b * X.ρ a =
      X.χ a • X.ρ b + X.χ b • X.ρ a +
      (X.χ (a*b) - X.χ a * X.χ b) • (1 : Module.End ℂ X.V) := by
  let e := Module.finBasisOfFinrankEq ℂ X.V hx
  let F := LinearMap.toMatrixAlgEquiv e
  have tr (g : G) : X.χ g = (F (X.ρ g)).trace := LinearMap.trace_eq_matrix_trace ℂ e _
  apply F.injective
  rw [tr (a*b), tr a, tr b, map_mul, map_add, map_add, map_add, map_mul, map_mul,
    map_smul, map_smul, map_smul, map_one]
  exact mat2 _ _

omit [Fintype G] in
lemma χ_zero_of_adj_zero (X : Irrep G) (hx : X.d = 2) (a : G) (hz : adj X.χ a = 0) :
    X.χ a = 0 := by
  rcases mul_eq_zero.mp hz with h|h
  · exact h
  have he := trace_formula X hx a a⁻¹
  have hinv : X.ρ a⁻¹ ≠ 0 := by
    intro hz'
    have q : X.ρ a⁻¹ * X.ρ a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    simp [hz'] at q
  have h2 : X.χ 1 = 2 := by rw [X.χ_one,hx]; norm_num
  rw [← map_mul, ← map_mul, mul_inv_cancel, inv_mul_cancel, map_one, h, h2,
    zero_smul, add_zero, mul_zero, sub_zero, two_smul ℂ] at he
  have hq := add_right_cancel (he.symm.trans (zero_add _).symm)
  exact (smul_eq_zero.mp hq).resolve_right hinv

omit [Fintype G] in
lemma comm_negative (X : Irrep G) (hx : X.d = 2) (a b : G)
    (ha : adj X.χ a = 0) (hb : adj X.χ b = 0) (hc : adj X.χ (a*b) = 0) :
    X.ρ (a*b*a⁻¹*b⁻¹) = -1 := by
  have he := trace_formula X hx a b
  rw [χ_zero_of_adj_zero X hx _ ha, χ_zero_of_adj_zero X hx _ hb,
    χ_zero_of_adj_zero X hx _ hc, zero_smul, zero_smul, zero_mul,
    sub_zero, zero_smul, add_zero, add_zero] at he
  rw [map_mul, map_mul, map_mul, eq_neg_of_add_eq_zero_left he,
    neg_mul, neg_mul, mul_assoc (X.ρ b) (X.ρ a), ← map_mul, mul_inv_cancel, map_one,
    mul_one, ← map_mul, mul_inv_cancel, map_one]

omit [Fintype G] in
lemma χ_negative (X : Irrep G) (c : G) (hc : X.ρ c = -1) (g : G) :
    X.χ (c * g) = -X.χ g ∧ X.χ (c*g)⁻¹ = -X.χ g⁻¹ := by
  have hi : X.ρ c⁻¹ = -1 := by
    have h : X.ρ c * X.ρ c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    simpa [hc, neg_eq_iff_eq_neg] using h
  simp [Irrep.χ, Representation.character, map_mul, hc, hi]

lemma entry_zero_of_minus (X Y Z : Irrep G) (c : G) (hx : X.ρ c = -1)
    (hy : Y.ρ c = -1) (hz : Z.ρ c = -1) : tensorEntry X Y Z = 0 := by
  let f (g : G) := X.χ g * Y.χ g * Z.χ g⁻¹
  have h : (∑ g, f g) = ∑ g, -(f g) := by
    exact Fintype.sum_equiv (Equiv.mulLeft c) _ _ (fun g => by
      change f g = -f (c*g)
      unfold f
      rw [(χ_negative X c hx g).1, (χ_negative Y c hy g).1, (χ_negative Z c hz g).2]
      ring)
  rw [Finset.sum_neg_distrib] at h
  have eq : (∑ g, f g) = 0 := by
    have hz2 : (2:ℂ) * ∑ g, f g = 0 := by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr h
    exact (mul_eq_zero.mp hz2).resolve_left (by norm_num)
  apply Nat.cast_injective (R := ℂ)
  rw [tensorEntry_character, eq, mul_zero, Nat.cast_zero]

/-- A degree-two representation behaves like the tetrahedral type if its
adjoint splits as 1 + an irreducible of degree three, and a,b,ab have trace zero. -/
def Tetra (X : Irrep G) : Prop :=
  X.d = 2 ∧ (∃ τ : Irrep G, τ.d = 3 ∧ ∀ g, adj X.χ g = 1 + τ.χ g) ∧
    ∃ a b : G, X.χ a = 0 ∧ X.χ b = 0 ∧ X.χ (a*b) = 0

omit [Fintype G] in
theorem Tetra.congr {X Y : Irrep G} (h : X.χ = Y.χ) (ht : Tetra X) : Tetra Y := by
  unfold Tetra
  rw [← degree_eq h, ← h]
  exact ht

/-- For X passing the character test, the tensor product X ⊗ Y has no
constituent of degree two whenever Y has degree two. -/
theorem no_overlap (X Y Z : Irrep G) (htx : Tetra X) (hy : Y.d = 2) (hz : Z.d = 2) :
    tensorEntry X Y Z = 0 := by
  obtain ⟨hx,⟨τ,ht,hχ⟩,⟨a,b,ha,hb,hc⟩⟩ := htx
  by_contra he
  have hm : ip (X.ρ.tprod Y.ρ).character Z.χ ≠ 0 := by
    rw [Representation.char_tensor]
    exact (tensorEntry_character X Y Z).symm.trans_ne (Nat.cast_ne_zero.mpr he)
  have hm' : ip (X.ρ.dual.tprod Z.ρ).character Y.χ ≠ 0 := by
    convert! hm using 1
    unfold ip
    congr 1
    refine Fintype.sum_equiv (Equiv.inv G) _ _ ?_
    intro g
    simp [Irrep.χ, mul_assoc, mul_comm, mul_left_comm]
  have hX : X.ρ.character 1 = 2 := by
    change X.χ 1 = _
    simp [hx]
  have hY := adj_leak X.ρ hX Y Z τ hy hz ht hχ hm
  have hZ := adj_leak X.ρ.dual (by simpa using hX) Z Y τ hz hy ht
    (fun g => by
      rw [← hχ]
      simp [adj, Irrep.χ, mul_comm]) hm'
  have hs (T : Irrep G) (hd : T.d = 2) (hg : ∀ g, adj T.χ g = 1 + τ.χ g) :
      T.ρ (a*b*a⁻¹*b⁻¹) = -1 := by
    apply comm_negative T hd a b <;> rw [hg, ← hχ] <;> simp [adj,ha,hb,hc]
  exact he (entry_zero_of_minus X Y Z _ (hs X hx hχ) (hs Y hy hY) (hs Z hz hZ))

/-- A one-half bound for the *whole* degree-two regular weight. -/
theorem degree_two_le_half [DecidableEq G] {ι : Type*} [Fintype ι] (R : ι → Irrep G)
    (hr : ∀ g : G, (∑ i, (R i).χ g) = if g = 1 then (Fintype.card G : ℂ) else 0)
    (X : Irrep G) (ht : Tetra X) :
    2 * (∑ i, if (R i).d = 2 then (R i).d else 0) ≤ Fintype.card G :=
  regular_mass_le_half R hr X (fun Y => Y.d = 2) (fun Y Z => no_overlap X Y Z ht)

/-- The unnormalized tetrahedral weight is a multiple of four. -/
theorem tetra_weight_dvd [DecidableEq G] {ι : Type*} [Fintype ι] (R : ι → Irrep G)
    (hr : ∀ g : G, (∑ i, (R i).χ g) = if g = 1 then (Fintype.card G : ℂ) else 0) :
    4 ∣ ∑ i, if Tetra (R i) then (R i).d else 0 :=
  regular_mass_dvd R hr 2 Tetra (fun _ h => h.1) (fun _ _ h => Tetra.congr h)

end TensorTest
end TotalProduct

