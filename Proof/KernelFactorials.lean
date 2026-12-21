module

public import Proof.KernelFactorialData
public import Proof.WGSpinMoments
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Certified tables for the arithmetic used by the finite sums. -/
namespace TotalProduct.KernelArithmetic

private def makeTable (f : ℕ → ℕ) : Array (Array ℕ) :=
  Array.ofFn (fun i : Fin 28 => Array.ofFn (fun j : Fin 16 => f (16*i.val+j.val)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem factorialData_correct :
    factorialData = makeTable Nat.factorial := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem oddData_correct :
    oddData = makeTable TP144.Qu.oddProduct := by
  decide +kernel

private def readTable (fallback : ℕ → ℕ) (data : Array (Array ℕ)) (n : ℕ) : ℕ :=
  if n < 448 then ((data[n/16]?.getD #[])[n%16]?).getD 0 else fallback n

private theorem readTable_ofFn (fallback : ℕ → ℕ) (n : ℕ) :
    readTable fallback (makeTable fallback) n = fallback n := by
  by_cases h : n < 448
  · have hb : n/16 < 28 := by omega
    have hi : n%16 < 16 := by omega
    simp [readTable,makeTable,h,hb,hi,Nat.div_add_mod]
  · simp [readTable,h]

def cachedFactorial (n : ℕ) : ℕ := readTable Nat.factorial factorialData n

def cachedOddProduct (n : ℕ) : ℕ := readTable TP144.Qu.oddProduct oddData n

def cachedChoose (n k : ℕ) : ℕ :=
  cachedFactorial n / (cachedFactorial k * cachedFactorial (n-k))

theorem cachedFactorial_eq (n : ℕ) : cachedFactorial n = n.factorial := by
  rw [cachedFactorial, factorialData_correct, readTable_ofFn]

theorem cachedOddProduct_eq (n : ℕ) : cachedOddProduct n = TP144.Qu.oddProduct n := by
  rw [cachedOddProduct, oddData_correct, readTable_ofFn]

theorem cachedChoose_eq {n k : ℕ} (hk : k ≤ n) : cachedChoose n k = n.choose k := by
  simp only [cachedChoose, cachedFactorial_eq, Nat.choose_eq_factorial_div_factorial hk]

end TotalProduct.KernelArithmetic

#print axioms TotalProduct.KernelArithmetic.cachedFactorial_eq
#print axioms TotalProduct.KernelArithmetic.cachedOddProduct_eq
