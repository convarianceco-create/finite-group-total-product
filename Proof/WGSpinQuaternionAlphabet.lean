module

public import Proof.WGRotationAlphabet
public import Proof.WGKleinBasis
public import Proof.WGProjectiveKernel
public import Proof.DerivedQuaternion
public import Proof.SpinPair

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! A projective spin alphabet for a degree-two representation in the quaternion case. -/
noncomputable section
namespace TP144.Qu
open TotalProduct QuaternionGroup Complex

private abbrev α : Q := a 1
private abbrev β : Q := xa 0
private abbrev γ : Q := a 2

private def S₀ : Q →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun q := S (q,0)
  map_one' := S_one
  map_mul' x y := by simpa only [timesL, turn_zero, add_zero] using S_mul (x,0) (y,0)

private theorem S₀_eq (q : Q) : S₀ q = spin (qcoord q) := by
  have h : ∀ q : Q, twiceLift (q,0) = dbl (qcoord q) := by decide +kernel
  change S (q,0) = _
  rw [S,h,spin_dbl, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

private theorem commutes_spin_pair (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hα : Commute A (S₀ α)) (hβ : Commute A (S₀ β)) :
    ∃ z : ℂ, A = z • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hα.eq
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hα.eq
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hβ.eq
  have ha : qcoord α = ⟨0,1,0,0⟩ := by decide +kernel
  have hb : qcoord β = ⟨0,0,1,0⟩ := by decide +kernel
  simp [S₀_eq, ha, spin, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
  simp [S₀_eq, hb, spin, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hf (y : ℂ) (hy : 2*I*y = 0) : y = 0 :=
    (mul_eq_zero.mp hy).resolve_left (mul_ne_zero (by norm_num) I_ne_zero)
  have h01' : A 0 1 = 0 := hf _ (by linear_combination -h01)
  have h10' : A 1 0 = 0 := hf _ (by linear_combination h10)
  have h11' : A 1 1 = A 0 0 := by linear_combination -h00
  refine ⟨A 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01', h10', h11']

private theorem label_relation (p : Labels) (q : Q) :
    S p * S₀ q = S₀ (Rot.labelAction p q) * S p := by
  have h : ∀ p : Labels, ∀ q : Q,
      timesL p (q,0) = timesL (Rot.labelAction p q,0) p := by decide +kernel
  change S p * S (q,0) = S (Rot.labelAction p q,0) * S p
  rw [← S_mul, ← S_mul, h]

private theorem has_spin_inverse (p : Labels) :
    ∃ u : Labels, S p * S u = 1 ∧ S u * S p = 1 := by
  have h : ∀ p : Labels, ∃ u : Labels, timesL p u = (1,0) ∧ timesL u p = (1,0) := by decide +kernel
  obtain ⟨u,hu,hv⟩ := h p
  exact ⟨u, by rw [← S_mul, hu, S_one], by rw [← S_mul, hv, S_one]⟩

private def labelPow (l : Labels) : ℕ → Labels
  | 0 => (1,0)
  | n+1 => timesL (labelPow l n) l

private theorem S_pow (l : Labels) (n : ℕ) : S (labelPow l n) = S l ^ n := by
  induction n with
  | zero => exact S_one
  | succ n ih => rw [labelPow, S_mul, ih, pow_succ]

private theorem spin_pow_twelve (l : Labels) : S l ^ 12 = 1 := by
  have h : ∀ l : Labels, labelPow l 12 = (1,0) := by decide +kernel
  rw [← S_pow, h, S_one]

private theorem norm_det_of_pow (A : Matrix (Fin 2) (Fin 2) ℂ) {n : ℕ} (hn : n ≠ 0)
    (h : A^n = 1) : ‖A.det‖ = 1 := by
  have hdet := congrArg Matrix.det h
  rw [Matrix.det_pow, Matrix.det_one] at hdet
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).mp
  rw [← norm_pow, hdet, norm_one]

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
private theorem spin_frame (X : Irrep G) (hd : X.d = 2)
    (e : Q ≃* commutator G) (hγ : X.ρ (e γ : G) = -1) :
    ∃ b : Module.Basis (Fin 2) ℂ X.V, ∀ q : Q,
      LinearMap.toMatrix b b (X.ρ (e q : G)) = S₀ q := by
  let M : Q →* Module.End ℂ X.V :=
    (X.ρ.comp (commutator G).subtype).comp e.toMonoidHom
  have ha : M α * M α = -1 := by
    rw [← map_mul, show α*α = γ by decide]
    exact hγ
  have hb : M β * M β = -1 := by
    rw [← map_mul, show β*β = γ by decide]
    exact hγ
  have hMg : M γ = -1 := hγ
  have hab : M α * M β = -(M β * M α) := by
    rw [← map_mul M α β, show α*β = γ*(β*α) by decide +kernel, map_mul, hMg, neg_one_mul, map_mul]
  obtain ⟨b,ha',hb',_⟩ := Klein.quaternion_basis hd (M α) (M β) ha hb hab
  let E := LinearMap.toMatrixAlgEquiv b
  let A := E.toMonoidHom.comp M
  have hα : A α = S₀ α := by
    change LinearMap.toMatrix b b (M α) = _
    rw [S₀_eq, show qcoord α = ⟨0,1,0,0⟩ by decide +kernel]
    exact ha'
  have hβ : A β = S₀ β := by
    change LinearMap.toMatrix b b (M β) = _
    rw [S₀_eq, show qcoord β = ⟨0,0,1,0⟩ by decide +kernel]
    exact hb'
  refine ⟨b,fun q => ?_⟩
  change A q = S₀ q
  have words : ∀ w : Q, ∃ n : Fin 4,
      w = α^n.val ∨ w = β * α^n.val := by decide +kernel
  obtain ⟨n,hn|hn⟩ := words q
  · rw [hn,map_pow,map_pow,hα]
  · rw [hn,map_mul,map_mul,map_pow,map_pow,hα,hβ]

theorem spin_alphabet_of_derived_frame (X : Irrep G) (hd : X.d = 2)
    (e : Q ≃* commutator G) (hγ : X.ρ (e γ : G) = -1) :
    ∃ (b : Module.Basis (Fin 2) ℂ X.V) (q : ℕ) (f : G → Symbol) (z : G → ℂ),
      (∀ g, ‖z g‖ = 1) ∧ (∀ g, LinearMap.toMatrix b b (X.ρ g) = z g • S (rep (f g))) ∧
      ∀ s : Symbol, Fintype.card {g // f g = s} = q := by
  obtain ⟨b,hb⟩ := spin_frame X hd e hγ
  obtain ⟨f,q,hf,hcard⟩ := Rot.quaternionRotation_uniform e
  let R := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp X.ρ
  have hr (x : Q) : R (e x : G) = S₀ x := hb x
  have phase (g : G) : ∃ z : ℂ, ‖z‖ = 1 ∧ R g = z • S (rep (f g)) := by
    let l := rep (f g)
    obtain ⟨r,hlr,hrl⟩ := has_spin_inverse l
    have hact (x : Q) : R g * S₀ x = S₀ (Rot.labelAction l x) * R g := by
      have hq : Rot.quaternionAction e g x = Rot.labelAction l x :=
        Rot.quaternionRotation_action e g (f g) (hf g) x
      have h₁ : g * (e x : G) * g⁻¹ = (e (Rot.labelAction l x) : G) := by
        have ht := congrArg (fun t => (e t : G)) hq
        simpa [Rot.quaternionAction] using ht
      have h₂ := congrArg (fun x => x*g) h₁
      simp only [mul_assoc, inv_mul_cancel, mul_one] at h₂
      rw [← hr, ← hr, ← map_mul, ← map_mul, h₂]
    have hComm (x : Q) : Commute (S r * R g) (S₀ x) := by
      have hconj : S r * S₀ (Rot.labelAction l x) = S₀ x * S r := by
        calc
          _ = S r * S₀ (Rot.labelAction l x) * (S l * S r) := by rw [hlr, mul_one]
          _ = S r * (S₀ (Rot.labelAction l x) * S l) * S r := by simp only [mul_assoc]
          _ = S₀ x * S r := by rw [← label_relation, ← mul_assoc (S r), hrl, one_mul]
      change (S r * R g) * S₀ x = S₀ x * (S r * R g)
      rw [mul_assoc (S r), hact, ← mul_assoc (S r), hconj, mul_assoc]
    obtain ⟨z,hz⟩ := commutes_spin_pair (S r * R g) (hComm α) (hComm β)
    have he : R g = z • S l := calc
      _ = S l * (S r * R g) := by rw [← mul_assoc, hlr, one_mul]
      _ = _ := by rw [hz, mul_smul_comm, mul_one]
    have hR : (R g)^Fintype.card G = 1 := by rw [← map_pow, pow_card_eq_one, map_one]
    have hdet := norm_det_of_pow _ (Fintype.card_pos (α := G)).ne' hR
    have hS := norm_det_of_pow _ (by decide : (12 : ℕ) ≠ 0) (spin_pow_twelve l)
    rw [he, Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow, hS, mul_one] at hdet
    exact ⟨z, (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp hdet, he⟩
  exact ⟨b,q,f,fun g => (phase g).choose, fun g => (phase g).choose_spec.1,
    fun g => (phase g).choose_spec.2, hcard⟩

theorem spin_alphabet_of_quaternion (X : Irrep G) (hx : TensorTest.Tetra X)
    (hc : Nat.card (commutator G) = 8) :
    ∃ (b : Module.Basis (Fin 2) ℂ X.V) (q : ℕ) (f : G → Symbol) (z : G → ℂ),
      (∀ g, ‖z g‖ = 1) ∧ (∀ g, LinearMap.toMatrix b b (X.ρ g) = z g • S (rep (f g))) ∧
      ∀ s : Symbol, Fintype.card {g // f g = s} = q := by
  obtain ⟨E⟩ := TensorTest.derived_quaternion hx hc
  let e := E.symm
  obtain ⟨c,hc₁,hc₂,hc₃,_⟩ := TensorTest.derived_squares hx hc
  have hγeq : e γ = c := by
    have hc' : E c * E c = 1 := by rw [← map_mul, hc₃, map_one]
    have hne : E c ≠ 1 := fun h => hc₁ (E.injective (h.trans (map_one E).symm))
    have hQ : ∀ q : Q, q*q=1 → q ≠ 1 → q = γ := by decide +kernel
    rw [← hQ (E c) hc' hne]
    exact E.symm_apply_apply c
  exact spin_alphabet_of_derived_frame X hx.1 e (by rw [hγeq]; exact hc₂)

end TP144.Qu

#print axioms TP144.Qu.spin_alphabet_of_quaternion

#print axioms TP144.Qu.spin_alphabet_of_derived_frame
