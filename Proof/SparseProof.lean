module

public import Proof.Compute
public import Proof.SpinPair

@[expose] public section

/-! Correctness of the executable four-coordinate calculation. -/
namespace Four
open MvPolynomial Polar TP144.Qu
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

theorem val_axis (i : Fin 4) : val (axis i) = (X i : F) := by
  let k : Fin 4 → Key := ![(1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1)]
  have h : dec (k i) = Finsupp.single i 1 := by
    ext j; fin_cases i <;> fin_cases j <;> simp [k, dec]
  change val (single (k i) 1) = _
  rw [val_single]
  simp only [atom, h, Int.cast_one]
  rfl

theorem val_const (c : ℤ) : val (constP c) = C (c:ℂ) := by
  have h : dec (0,0,0,0) = 0 := by ext i; fin_cases i <;> simp [dec]
  rw [constP, val_single]
  simp [atom,h]

theorem val_minus (p q : Poly) : val (minus p q) = val p - val q := by
  simp [minus, val_addMul, val_const, sub_eq_add_neg]

theorem val_oct (a b c d : Poly) :
    val (oct a b c d) = octic (val a) (val b) (val c) (val d) := by
  simp only [oct, val_minus, val_times, val_pow, val_const, xyz, val_plus, octic,
    Int.cast_ofNat, map_ofNat]

theorem val_letters :
    val letters = block (X 0) (X 1) (X 2) (X 3) := by
  simp only [letters, val_times, val_const, val_oct, xyz, val_axis, Int.cast_neg,
    Int.cast_ofNat, map_neg, map_ofNat, block, prod4]

theorem val_diag : val diag = 2 * X (0 : Fin 4) := by
  simp only [diag,val_times,val_const,val_axis,Int.cast_ofNat,map_ofNat]

theorem val_negN : val negN = -normSq := by
  simp [negN,val_times,val_const,val_plus,val_pow,val_axis,normSq]

def scaledTrace (n : ℕ) : F := (2:F)^n * lucas (X 0) (C ((4:ℂ)⁻¹)*normSq) n

theorem recurrence (n : ℕ) : scaledTrace (n+2) =
    scaledTrace n * (-normSq) + scaledTrace (n+1) * (2 * X 0) := by
  have h : (2:F)^2*C ((4:ℂ)⁻¹) = 1 := by
    rw [← map_ofNat C 2, ← map_pow, ← map_mul, show (2:ℂ)^2 * (4:ℂ)⁻¹ = 1 by norm_num, map_one]
  unfold scaledTrace
  rw [lucas, pow_succ _ (n+1), pow_succ]
  linear_combination -((2:F)^n * normSq * lucas (X 0) (C ((4:ℂ)⁻¹)*normSq) n) * h

theorem val_iter (n : ℕ) :
    val (iter n).1 = scaledTrace n ∧ val (iter n).2 = scaledTrace (n+1) := by
  induction n with
  | zero => simp [iter,val_const,val_diag,scaledTrace,lucas,map_ofNat]
  | succ n ih =>
    rw [iter]
    exact ⟨ih.2, by simp only [val_addMul,val_times,ih.1,ih.2,val_negN,val_diag,recurrence n]⟩

theorem fact_dec (k : Key) : fact (R:=ℂ) (dec k) = (factorials k : ℂ) := by
  simp [fact, factorials, Fin.prod_univ_succ, dec]
  ring

theorem combine_val (p q : Poly) :
    (combine p q : ℂ) = pair (val p) (val q) := by
  suffices h : ∀ l : List Entry,
      (((l.map fun a => (factorials a.1 : ℤ) * get p a.1 * a.2).sum : ℤ) : ℂ) =
        pair (l.map atom).sum (val p) from
    (h q.toList).trans (pair_comm (val q) (val p))
  intro l
  induction l with
  | nil => simp [pair]
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, Int.cast_add, ih, List.map_cons, List.sum_cons, pair_add,
        pair_comm (atom a),atom,pair_monomial,coeff_val,fact_dec]
    push_cast
    rfl

theorem answer_eq : (answer 12 : ℂ) =
    (2:ℂ)^144 * pair target2 (block (X 0) (X 1) (X 2) (X 3) ^ 12) := by
  rw [answer,combine_val,(val_iter _).1,val_pow,val_letters,scaledTrace]
  have c : (2:F)^144 = C ((2:ℂ)^144) := by rw [map_pow,map_ofNat]
  rw [show 12*12=144 by decide, c, pair_cmul]
  rfl

end
end Four
#print axioms Four.answer_eq
