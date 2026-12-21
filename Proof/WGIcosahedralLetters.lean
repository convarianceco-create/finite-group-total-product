module

public import Proof.WGOctahedralLetters
public import Proof.WGIcosahedralTrace
public import Mathlib.Algebra.Quaternion
public import Mathlib.NumberTheory.Zsqrtd.ToReal
public import Mathlib.Tactic.LinearCombination

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The sixty projective icosahedral letters, represented by four times a unit quaternion. -/
namespace TP144.Qu.Icosahedral

open Complex Matrix

abbrev Golden := Zsqrtd 5
abbrev Raw := Quaternion Golden
abbrev Label := (Fin 4 ⊕ (Bool × Bool × Bool)) ⊕ (Fin 12 × Bool × Bool)

def identityLabel : Label := Sum.inl (Sum.inl 0)
def threeLabel : Label := Sum.inl (Sum.inr (false,false,false))
def twoLabel (other : Bool) : Label := Sum.inr (0,other,other)
def axisLabel (i : Fin 3) : Label := Sum.inl (Sum.inl i.succ)

def signed {R : Type*} [Neg R] (e : Bool) (x : R) : R := if e then -x else x

def evenPermutations : Fin 12 → Fin 4 → Fin 4 := ![
  ![0,1,2,3], ![0,2,3,1], ![0,3,1,2], ![1,0,3,2],
  ![1,2,0,3], ![1,3,2,0], ![2,0,1,3], ![2,1,3,0],
  ![2,3,0,1], ![3,0,2,1], ![3,1,0,2], ![3,2,1,0]]

private def tuple (f : Fin 4 → Golden) : Raw :=
  ⟨f 0,f 1,f 2,f 3⟩

def raw : Label → Raw
  | Sum.inl (Sum.inl i) => tuple (fun j => if i = j then 4 else 0)
  | Sum.inl (Sum.inr (e,f,g)) => ⟨2,signed e 2,signed f 2,signed g 2⟩
  | Sum.inr (i,e,f) =>
    let coordinates : Fin 4 → Golden := ![0,2,signed e ⟨1,1⟩,signed f ⟨-1,1⟩]
    tuple (coordinates ∘ evenPermutations i)

private def squaredLength (a : Raw) : Golden := a.re^2 + a.imI^2 + a.imJ^2 + a.imK^2

private instance : DecidableEq Raw := (Quaternion.equivProd Golden).injective.decidableEq

theorem squaredLength_raw : ∀ a : Label, squaredLength (raw a) = 16 := by decide +kernel

private def projectivelyDistinct (a b : Label) : Prop :=
  raw a = raw b ∨ raw a = -raw b → a = b

private instance (a b : Label) : Decidable (projectivelyDistinct a b) := by
  unfold projectivelyDistinct
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
private theorem raw_eq_or_neg_injective : ∀ a b : Label, projectivelyDistinct a b := by
  decide +kernel

private def scaledProduct (a b c : Label) : Prop :=
    raw a * raw b = (4 : Raw) * raw c ∨
      raw a * raw b = -((4 : Raw) * raw c)

private instance (a b c : Label) : Decidable (scaledProduct a b c) := by
  unfold scaledProduct
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
private theorem raw_generators_closed : ∀ a : Label, ∀ e : Bool,
    (∃ c : Label, scaledProduct (twoLabel e) a c) ∧
    (∃ c : Label, scaledProduct threeLabel a c) := by decide +kernel

noncomputable section

private def embed : Golden →+* ℂ :=
  Complex.ofRealHom.comp (Zsqrtd.toReal (d := 5) (by decide))

private theorem embed_four : embed (4 : Golden) = 4 := map_ofNat _ _
private theorem embed_sixteen : embed (16 : Golden) = 16 := map_ofNat _ _

private theorem embed_sqrtd : embed (⟨0,1⟩ : Golden) = (Real.sqrt 5 : ℂ) := by
  simp [embed, Zsqrtd.toReal_apply]

private theorem embed_injective : Function.Injective embed := by
  refine Complex.ofReal_injective.comp (Zsqrtd.toReal_injective _ ?_)
  intro n hn
  have hb : -2 ≤ n ∧ n ≤ 2 := by
    constructor
    · by_contra! h
      nlinarith only [hn,mul_nonneg (show 0 ≤ -n-3 by omega) (show 0 ≤ -n+3 by omega)]
    · by_contra! h
      nlinarith only [hn,mul_nonneg (show 0 ≤ n-3 by omega) (show 0 ≤ n+3 by omega)]
  obtain ⟨hl,hg⟩ := hb
  interval_cases n <;> norm_num at hn

private def spinRaw (a : Raw) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![embed a.re + embed a.imI * I, embed a.imJ + embed a.imK * I;
    -embed a.imJ + embed a.imK * I, embed a.re - embed a.imI * I]

private theorem spinRaw_mul (a b : Raw) : spinRaw (a*b) = spinRaw a * spinRaw b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinRaw, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

private theorem spinRaw_neg (a : Raw) : spinRaw (-a) = -spinRaw a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinRaw] <;> ring

private theorem spinRaw_injective : Function.Injective spinRaw := by
  intro a b h
  have h00 := congrArg (fun M : ComplexMatrix => M 0 0) h
  have h01 := congrArg (fun M : ComplexMatrix => M 0 1) h
  have h10 := congrArg (fun M : ComplexMatrix => M 1 0) h
  have h11 := congrArg (fun M : ComplexMatrix => M 1 1) h
  simp only [spinRaw,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at h00 h01 h10 h11
  apply QuaternionAlgebra.ext
  · exact embed_injective (by linear_combination (h00+h11)/2)
  · apply embed_injective
    linear_combination -Complex.I*(h00-h11)/2 + (embed a.imI-embed b.imI)*Complex.I_sq
  · exact embed_injective (by linear_combination (h01-h10)/2)
  · apply embed_injective
    linear_combination -Complex.I*(h01+h10)/2 + (embed a.imK-embed b.imK)*Complex.I_sq

private theorem spinRaw_four : spinRaw 4 = (4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  change spinRaw ⟨4,0,0,0⟩ = _
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [spinRaw,Matrix.one_apply,embed_four]

private theorem spinRaw_det (a : Raw) : (spinRaw a).det = embed (squaredLength a) := by
  rw [Matrix.det_fin_two]
  change (embed a.re+embed a.imI*I)*(embed a.re-embed a.imI*I) -
    (embed a.imJ+embed a.imK*I)*(-embed a.imJ+embed a.imK*I) = _
  simp only [squaredLength,map_add,map_pow]
  linear_combination (-(embed a.imI)^2-(embed a.imK)^2)*Complex.I_sq

def letter (a : Label) : Matrix (Fin 2) (Fin 2) ℂ := (1/4 : ℂ) • spinRaw (raw a)

def coordinates (a : Label) : Fin 4 → ℂ :=
  ![embed (raw a).re / 4,embed (raw a).imI / 4,embed (raw a).imJ / 4,embed (raw a).imK / 4]

theorem letter_matrix (a : Label) : letter a =
    !![coordinates a 0+coordinates a 1*I,coordinates a 2+coordinates a 3*I;
      -coordinates a 2+coordinates a 3*I,coordinates a 0-coordinates a 1*I] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [letter,spinRaw,coordinates] <;> ring

theorem coordinates_axis (a : Fin 4) (i : Fin 4) :
    coordinates (Sum.inl (Sum.inl a)) i = if a = i then 1 else 0 := by
  fin_cases i <;> simp [coordinates,raw,tuple,apply_ite embed,embed_four] <;> split <;> norm_num

theorem coordinates_tetra (e f g : Bool) :
    coordinates (Sum.inl (Sum.inr (e,f,g))) =
      ![1/2,signed e (1/2),signed f (1/2),signed g (1/2)] := by
  funext i
  cases e <;> cases f <;> cases g <;> fin_cases i <;>
    norm_num [coordinates,raw,signed,map_ofNat]

theorem coordinates_golden (j : Fin 12) (e f : Bool) :
    coordinates (Sum.inr (j,e,f)) =
      ![0,1/2,signed e (highTrace/2),signed f (lowTrace/2)] ∘ evenPermutations j := by
  let v : Fin 4 → Golden := ![0,2,signed e ⟨1,1⟩,signed f ⟨-1,1⟩]
  have hv (i : Fin 4) : embed (v i) / 4 =
      (![0,1/2,signed e (highTrace/2),signed f (lowTrace/2)] : Fin 4 → ℂ) i := by
    fin_cases i <;> cases e <;> cases f <;>
      norm_num [v,signed,embed,Zsqrtd.toReal_apply,highTrace,lowTrace] <;> ring
  funext i
  fin_cases i <;> exact hv _

theorem letter_det (a : Label) : (letter a).det = 1 := by
  rw [letter,Matrix.det_smul,spinRaw_det,squaredLength_raw]
  norm_num [embed_sixteen]

theorem identity_letter : letter identityLabel = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [letter, identityLabel, raw, tuple, spinRaw, Matrix.one_apply,embed_four]

theorem letter_eq_smul_injective {a b : Label} {z : ℂ} (h : letter a = z • letter b) : a = b := by
  have hz : z*z = 1 := by
    have hd := congrArg Matrix.det h
    simpa only [letter_det,Matrix.det_smul,Fintype.card_fin,pow_two,mul_one,eq_comm] using hd
  rcases mul_self_eq_one_iff.mp hz with hz | hz
  · rw [hz,one_smul] at h
    exact raw_eq_or_neg_injective a b
      (Or.inl (spinRaw_injective (smul_right_injective _ (by norm_num : (1/4:ℂ) ≠ 0) h)))
  · rw [hz,neg_one_smul,letter,letter,← smul_neg,← spinRaw_neg] at h
    exact raw_eq_or_neg_injective a b
      (Or.inr (spinRaw_injective (smul_right_injective _ (by norm_num : (1/4:ℂ) ≠ 0) h)))

private theorem spinRaw_trace (a : Raw) : (spinRaw a).trace = 2 * embed a.re := by
  simp [spinRaw,Matrix.trace_fin_two]
  ring

theorem letter_trace (a : Label) : (letter a).trace = embed (raw a).re / 2 := by
  rw [letter,Matrix.trace_smul,spinRaw_trace,smul_eq_mul]
  ring

theorem two_letter_trace (e : Bool) : (letter (twoLabel e)).trace = 0 := by
  rw [letter_trace]
  change embed 0 / 2 = _
  simp

theorem three_letter_trace : (letter threeLabel).trace = 1 := by
  rw [letter_trace]
  change embed 2 / 2 = _
  rw [map_ofNat]
  norm_num

theorem axes_anticommute :
    letter (axisLabel 0) * letter (axisLabel 1) = -(letter (axisLabel 1) * letter (axisLabel 0)) := by
  have h : raw (axisLabel 0)*raw (axisLabel 1) = -(raw (axisLabel 1)*raw (axisLabel 0)) := by
    decide +kernel
  simp only [letter,smul_mul_smul_comm,← spinRaw_mul]
  rw [h,spinRaw_neg,smul_neg]

theorem generator_product_trace (e : Bool) :
    (letter (twoLabel e) * letter threeLabel).trace = if e then lowTrace else -highTrace := by
  unfold letter
  rw [smul_mul_smul_comm,← spinRaw_mul,Matrix.trace_smul,spinRaw_trace,smul_eq_mul]
  have hr₀ : (raw (twoLabel false)*raw threeLabel).re = ⟨-4,-4⟩ := by decide +kernel
  have hr₁ : (raw (twoLabel true)*raw threeLabel).re = ⟨-4,4⟩ := by decide +kernel
  cases e
  · rw [hr₀]
    simp [embed,Zsqrtd.toReal_apply,highTrace]
    ring
  · rw [hr₁]
    simp [embed,Zsqrtd.toReal_apply,lowTrace]
    ring

private theorem scaledProduct_letter {a b c : Label} (h : scaledProduct a b c) :
    letter a * letter b = letter c ∨ letter a * letter b = -letter c := by
  unfold letter
  rw [smul_mul_smul_comm,← spinRaw_mul]
  rcases h with h | h
  · left
    rw [h,spinRaw_mul,spinRaw_four,smul_mul_assoc,one_mul,smul_smul]
    norm_num
  · right
    rw [h,spinRaw_neg,smul_neg,neg_inj,spinRaw_mul,spinRaw_four,smul_mul_assoc,one_mul,smul_smul]
    norm_num

theorem generators_left_closed (a : Label) (e : Bool) :
    (∃ c : Label, letter (twoLabel e) * letter a = letter c ∨
      letter (twoLabel e) * letter a = -letter c) ∧
    (∃ c : Label, letter threeLabel * letter a = letter c ∨
      letter threeLabel * letter a = -letter c) := by
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := raw_generators_closed a e
  exact ⟨⟨c,scaledProduct_letter hc⟩,⟨d,scaledProduct_letter hd⟩⟩

end

end TP144.Qu.Icosahedral

#print axioms TP144.Qu.Icosahedral.generators_left_closed
#print axioms TP144.Qu.Icosahedral.letter_eq_smul_injective
#print axioms TP144.Qu.Icosahedral.generator_product_trace
