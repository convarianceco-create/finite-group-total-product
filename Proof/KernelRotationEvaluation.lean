module

public import Proof.KernelRotationGridShape
public import Proof.WGRotationGrid
public import Proof.KernelFactorials
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Evaluate the rotation sum in independently checked slices of the outer triangle. -/
namespace TP144.Rot
open Finset Polar.Three TotalProduct.KernelArithmetic

private theorem factorial_eq_pred (n : ℕ) :
    (n.factorial : ℤ) = (max n 1 : ℕ) * ((n-1).factorial : ℤ) := by
  cases n with
  | zero => decide
  | succ n => simp [Nat.factorial_succ]

private def w6Factored (a b c x y z : ℕ) : ℤ :=
  let r := 2*(a+x+y)
  let s := 2*(b+y+z)
  let t := 2*(c+z+x)
  let R : ℤ := (max r 1 : ℕ)
  let S : ℤ := (max s 1 : ℕ)
  let T : ℤ := (max t 1 : ℕ)
  (3*R*S*T - 4*(a*S*T + b*R*T + c*R*S) +
    4*((a*b-y*y)*T + (a*c-x*x)*S + (b*c-z*z)*R)) *
    (cachedFactorial (r-1) * (cachedFactorial (s-1) : ℤ) * cachedFactorial (t-1))

private theorem w6Factored_eq (a b c x y z : ℕ) :
    w6Factored a b c x y z = w6 a b c x y z := by
  simp only [w6Factored,w6,cachedFactorial_eq]
  rw [factorial_eq_pred (2*(a+x+y)), factorial_eq_pred (2*(b+y+z)),
    factorial_eq_pred (2*(c+z+x))]
  ring

def pairRows (q : ℕ) (u : RowTable) : RowTable :=
  tabulateRows (2*q) (fun x y z => lookupRows u x y z * lookupRows u y z x)

def gridChunk (q : ℕ) (u v : RowTable) (a : ℕ) : ℤ :=
  ∑ b ∈ range (2*q-a+1),
    let c := 2*q-a-b
    lookupRows u a b c * diagSum (2*q) (fun x y z =>
      w6Factored a b c x y z * lookupRows v x y z)

def gridSumFrom (q : ℕ) (u : RowTable) : ℤ :=
  ∑ a : Fin (2*q+1), gridChunk q u (pairRows q u) a.val

private theorem diagSum_range (n : ℕ) (f : ℕ → ℕ → ℕ → ℤ) :
    diagSum n f = ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1), f a b (n-a-b) := by
  unfold diagSum
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem gridSumFrom_eq {q : ℕ} (hq : q ≤ 12) :
    gridSumFrom q (evaluateGrid q) = uniformGridSum q := by
  unfold gridSumFrom uniformGridSum
  rw [Fin.sum_univ_eq_sum_range, diagSum_range]
  refine sum_congr rfl fun a ha => ?_
  unfold gridChunk
  refine sum_congr rfl fun b hb => ?_
  have ha' := mem_range.mp ha
  have hb' := mem_range.mp hb
  simp only [diagSum]
  rw [mul_sum]
  refine sum_congr rfl fun xy hxy => ?_
  rw [mul_sum]
  refine sum_congr rfl fun yz hyz => ?_
  have hx := Finset.mem_antidiagonal.mp hxy
  have hy := Finset.mem_antidiagonal.mp hyz
  unfold pairRows
  rw [lookupRows_tabulate (n := 2*q) (by omega) _ xy.1 yz.1 yz.2 (by omega),
    w6Factored_eq]
  rw [lookupRows_evaluateGrid hq (by omega : a+b+(2*q-a-b) = 2*q),
    lookupRows_evaluateGrid hq (by omega : xy.1+yz.1+yz.2 = 2*q),
    lookupRows_evaluateGrid hq (by omega : yz.1+yz.2+xy.1 = 2*q)]
  ring

theorem answer3_eq_gridSum : answer3 = uniformGridSum 12 := rfl

end TP144.Rot

#print axioms TP144.Rot.gridSumFrom_eq
#print axioms TP144.Rot.answer3_eq_gridSum
