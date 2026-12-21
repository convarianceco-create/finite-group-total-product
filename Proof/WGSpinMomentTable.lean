module

public import Proof.WGSpinMomentEvaluation

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Exact values through order 960, with shared arrays for the rational moments. -/
namespace TP144.Qu
open TotalProduct Finset

@[noinline] private def readIntegers (value : ℕ → ℕ) (table : Array ℕ) (n : ℕ) : ℕ :=
  if h : n < table.size then table[n] else value n

private theorem readIntegers_correct (value : ℕ → ℕ) (size : ℕ) :
    readIntegers value (Array.ofFn (fun i : Fin size => value i.val)) = value := by
  funext n
  simp [readIntegers]

private def factorialMoment (factorial odds : ℕ → ℕ) (a b : ℕ) : ℚ :=
  ((∑ j ∈ range (b+1), factorial b / (factorial j * factorial (b-j)) * odds (a+j)^2 *
    odds (a+(b-j)) * 2^(b-j) * (factorial (2*(a+j)+(b-j)) / factorial (2*(a+j))) : ℕ) : ℚ) /
      (odds (3*a+2*b+1) : ℚ)

private theorem factorialMoment_correct : factorialMoment Nat.factorial oddProduct = monomialMoment := by
  funext a b
  unfold factorialMoment monomialMoment monomialMomentNumerator
  congr 2
  refine sum_congr rfl fun j hj => ?_
  rw [← Nat.choose_eq_factorial_div_factorial (show j ≤ b from Nat.le_of_lt_succ (mem_range.mp hj)),
    ← Nat.ascFactorial_eq_div]

private def makeMomentTable (value : ℕ → ℕ → ℚ) (rows cols : ℕ) : Array (Array ℚ) :=
  Array.ofFn (fun a : Fin rows => Array.ofFn (fun b : Fin cols => value a.val b.val))

@[noinline] private def readMomentTable (value : ℕ → ℕ → ℚ) (table : Array (Array ℚ)) (a b : ℕ) : ℚ :=
  if ha : a < table.size then
    let row := table[a]
    if hb : b < row.size then row[b] else value a b
  else value a b

private theorem readMomentTable_correct (value : ℕ → ℕ → ℚ) (rows cols : ℕ) :
    readMomentTable value (makeMomentTable value rows cols) = value := by
  funext a b
  by_cases ha : a < rows <;> by_cases hb : b < cols <;>
    simp [readMomentTable, makeMomentTable, ha, hb]

def tetraMomentTable : Array ℚ :=
  let factorials := Array.ofFn (fun i : Fin 562 => i.val.factorial)
  let odds := Array.ofFn (fun i : Fin 683 => oddProduct i.val)
  let fastMoment := factorialMoment (readIntegers Nat.factorial factorials) (readIntegers oddProduct odds)
  let monomials := readMomentTable fastMoment (makeMomentTable fastMoment 121 161)
  let complements := complementMoment monomials
  let moments := readMomentTable complements (makeMomentTable complements 121 161)
  Array.ofFn (fun r : Fin 40 => tetraMomentSum moments (r.val+1))

@[simp] theorem tetraMomentTable_size : tetraMomentTable.size = 40 := by simp [tetraMomentTable]

theorem tetraMomentTable_get (r : Fin 40) :
    tetraMomentTable[r.val]'(by simp) = tetraMoment (r.val+1) := by
  simp only [tetraMomentTable, Array.getElem_ofFn, readMomentTable_correct, tetraMoment]
  rw [readIntegers_correct, readIntegers_correct, factorialMoment_correct]

def tetraHalfLoad (r : ℕ) (value : ℚ) : ℚ := (3:ℚ)^(9*r) * |value| / (2 * (16:ℚ)^(2*r))

theorem answer_eq_rat (r : ℕ) (hr : 0 < r) :
    (Four.answer (2*r) : ℚ) = ((16:ℚ)^(4*r) * (2*((24*r).factorial : ℚ)) * (-1)^r) * tetraMoment r := by
  apply Rat.cast_injective (α := ℂ)
  push_cast
  rw [tetraMoment_correct r hr]
  exact answer_eq_tetra_moment r hr

theorem spinRowCheck_of_tetraHalfLoad (r : ℕ) (hr : 0 < r) (hd : 0 < (row (24*r)).2)
    (h : tetraHalfLoad r (tetraMoment r) ≤ (row (24*r)).1 / ((row (24*r)).2 : ℚ)) : spinRowCheck r := by
  have he : ((Four.answer (2*r)).natAbs : ℚ) =
      ((16:ℚ)^(4*r) * (2*((24*r).factorial : ℚ))) * |tetraMoment r| := by
    rw [Nat.cast_natAbs, Int.cast_abs, answer_eq_rat r hr, abs_mul, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, mul_one, abs_of_pos (by positivity : 0 < (16:ℚ)^(4*r) * (2*((24*r).factorial : ℚ)))]
  have hpow : (2:ℚ)^(24*r) = (16:ℚ)^(4*r) * (16:ℚ)^(2*r) := by
    have h₁ : (2 : ℚ)^4 = 16 := by norm_num
    rw [← h₁, ← pow_mul, ← pow_mul, ← pow_add, show 4*(4*r)+4*(2*r) = 24*r by omega]
  have hd' : (0 : ℚ) < (row (24*r)).2 := by exact_mod_cast hd
  have hcap := (div_le_div_iff₀ (by positivity : 0 < (2:ℚ)*16^(2*r)) hd').mp h
  refine ⟨hd, ?_⟩
  have hh : (3:ℚ)^(9*r) * ((Four.answer (2*r)).natAbs : ℚ) * ((row (24*r)).2 : ℚ) ≤
      (2*((row (24*r)).1 : ℚ)) * ((2:ℚ)^(24*r) * (2*((24*r).factorial : ℚ))) := by
    rw [he, hpow]
    convert mul_le_mul_of_nonneg_left hcap (by positivity :
      0 ≤ (16:ℚ)^(4*r) * (2*((24*r).factorial : ℚ))) using 1 <;> ring
  exact_mod_cast hh

end TP144.Qu

#print axioms TP144.Qu.tetraMomentTable_get
#print axioms TP144.Qu.answer_eq_rat
#print axioms TP144.Qu.spinRowCheck_of_tetraHalfLoad
