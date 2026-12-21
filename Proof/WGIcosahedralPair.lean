module

public import Proof.WGIcosahedralModel
public import Proof.WGSpinSquareBias

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The actual icosahedral ordering bias as a four-coordinate trace pairing. -/
noncomputable section
namespace TP144.Qu.Icosahedral
open TotalProduct MvPolynomial Polar Complex Finset

def form (a : Label) : Forms := ∑ i, C (coordinates a i) * X i

def alphabetForm : Forms := ∏ a : Label, form a

private def fullPencil : Mat :=
  !![X 0+X 1*C I, X 2+X 3*C I; -X 2+X 3*C I, X 0-X 1*C I]

private theorem pencil_of_letters :
    (substLin (fun i a => coordinates a i)).toRingHom.mapMatrix fullPencil =
      pencil letter := by
  apply Matrix.ext
  intro i j
  rw [pencil,Matrix.sum_apply]
  change substLin (fun i a => coordinates a i) (fullPencil i j) = _
  fin_cases i <;> fin_cases j <;>
    simp [fullPencil,substLin_X,sum_mul,← sum_add_distrib,← sum_sub_distrib,← sum_neg_distrib,
      -Fintype.sum_sum_type] <;>
    refine sum_congr rfl fun k _ => ?_ <;>
    simp [letter_matrix] <;> ring

private theorem full_trace (n : ℕ) : (fullPencil^n).trace = Four.scaledTrace n := by
  have htwo : (2 : Forms) * C ((2:ℂ)⁻¹) = 1 := by
    rw [← map_ofNat C 2, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  have hB : fullPencil = (2 : Forms) • B := by
    unfold B fullPencil
    rw [smul_smul,htwo,one_smul]
  rw [hB,smul_pow,Matrix.trace_smul,smul_eq_mul,trace_lucas]
  rfl

theorem pair_alphabet (n q : ℕ) :
    pair (Matrix.trace ((entryVars (Fin 2) ℂ)^n))
      (∏ a : Label, letterForm (letter a)^q) =
        pair (Four.scaledTrace n) (alphabetForm^q) := by
  classical
  let m : Label →₀ ℕ := q • full Label
  have hm (a : Label) : m a = q := by
    simp only [m,Finsupp.smul_apply,nsmul_eq_mul,full,Finsupp.finsetSum_apply,Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    simp
  have hp := trace_pair letter m n
  simp only [hm] at hp
  have htrace (A : Mat) :
      ((substLin (fun i a => coordinates a i)).toRingHom.mapMatrix A).trace =
        substLin (fun i a => coordinates a i) A.trace := by
    simp [Matrix.trace,Matrix.diag]
  have hc := coeff_substLin (fun i a => coordinates a i) (Matrix.trace (fullPencil^n)) m
  rw [← htrace,map_pow,pencil_of_letters,full_trace] at hc
  simp only [hm,prod_pow] at hc
  exact hp.symm.trans hc

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem norm_bias_eq_pair_of_alternating_five (Y : Irrep G) (hd : Y.d = 2)
    (e : (G ⧸ Y.scalarSubgroup) ≃* alternatingGroup (Fin 5)) :
    ∃ r : ℕ, 0 < r ∧ Fintype.card G = 2*(60*r) ∧
      ‖Y.bias‖ = ‖pair (Four.scaledTrace (2*(60*r))) (alphabetForm^(2*r))‖ /
        (2 * ((2*(60*r)).factorial : ℝ)) := by
  classical
  obtain ⟨B,q,f,z,hq,he,hz,hm,hcard⟩ := alphabet_of_projective_alternating_five Y hd e
  have hL : Fintype.card Label = 60 := by decide +kernel
  have hn : Fintype.card G = 60*q := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f),Fintype.card_sigma]
    simp [hcard,hL]
  obtain ⟨r,hr⟩ := he
  have hq' : q = 2*r := by omega
  have hn' : Fintype.card G = 2*(60*r) := by rw [hn,hq']; ring
  have hp := Y.norm_bias_eq_pair_of_uniform B f letter z hz hm q hcard
  rw [hd,Nat.cast_ofNat,hn',hq',pair_alphabet] at hp
  exact ⟨r,by omega,hn',hp⟩

end TP144.Qu.Icosahedral

#print axioms TP144.Qu.Icosahedral.norm_bias_eq_pair_of_alternating_five
