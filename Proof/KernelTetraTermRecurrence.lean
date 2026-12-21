module

public import Proof.KernelTetraEval

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! A recurrence for consecutive integer summands in a monomial moment. -/
namespace TP144.Qu.Kernel
open Finset TotalProduct.KernelArithmetic

private def rawTerm (a b j : ℕ) : ℕ :=
  b.choose j * oddProduct (a+j)^2 * oddProduct (a+(b-j)) *
    2^(b-j) * (2*(a+j)+1).ascFactorial (b-j)

private def firstTerm (a b : ℕ) : ℕ :=
  cachedOddProduct a^2 * cachedOddProduct (a+b) * 2^b *
    (cachedFactorial (2*a+b) / cachedFactorial (2*a))

private theorem firstTerm_eq (a b : ℕ) : firstTerm a b = rawTerm a b 0 := by
  simp [firstTerm,rawTerm,cachedOddProduct_eq,cachedFactorial_eq,Nat.ascFactorial_eq_div]

private def stepNum (a b j : ℕ) : ℕ :=
  (b-j)*(2*(a+j)+1)*(2*(a+j)+(b-(j+1))+2)

private def stepDen (a b j : ℕ) : ℕ :=
  (j+1)*2*(2*(a+(b-(j+1)))+1)*(2*(a+j)+2)

private theorem rising_step (u m : ℕ) :
    ((2*u+2)*(2*u+3).ascFactorial m)*(2*u+1) =
      (2*u+1).ascFactorial (m+1)*(2*u+m+2) := by
  have h₁ := Nat.succ_ascFactorial (2*u+2) m
  rw [← Nat.ascFactorial_succ] at h₁
  have h₂ := Nat.succ_ascFactorial (2*u+1) (m+1)
  calc
    _ = (2*u+1)*(2*u+2).ascFactorial (m+1) := by rw [h₁]; ring
    _ = _ := by
      rw [h₂]
      have he : 2*u+1+(m+1) = 2*u+m+2 := by omega
      rw [he,mul_comm]

private theorem rawTerm_step {a b j : ℕ} (h : j < b) :
    rawTerm a b (j+1) * stepDen a b j = rawTerm a b j * stepNum a b j := by
  let u := a+j
  let m := b-(j+1)
  have hm : b-j = m+1 := by unfold m; omega
  have hc := Nat.choose_succ_right_eq b j
  rw [hm] at hc
  unfold rawTerm stepDen stepNum
  rw [hm,show a+(j+1) = u+1 by unfold u; omega,
    show 2*(u+1)+1 = 2*u+3 by omega]
  change b.choose (j+1)*oddProduct (u+1)^2*oddProduct (a+m)*2^m*(2*u+3).ascFactorial m *
      ((j+1)*2*(2*(a+m)+1)*(2*u+2)) =
    b.choose j*oddProduct u^2*oddProduct (a+m+1)*2^(m+1)*(2*u+1).ascFactorial (m+1) *
      ((m+1)*(2*u+1)*(2*u+m+2))
  calc
    _ = (b.choose (j+1)*(j+1)) * (oddProduct u^2*oddProduct (a+m+1)*2^(m+1)) *
        (((2*u+2)*(2*u+3).ascFactorial m)*(2*u+1)) * (2*u+1) := by
      rw [oddProduct_succ u,oddProduct_succ (a+m),pow_succ]
      ring
    _ = _ := by rw [hc,rising_step]; ring

private def advance (a b j : ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
  let next := acc.1 * stepNum a b j / stepDen a b j
  (next,acc.2+next)

private theorem advance_eq {a b j s : ℕ} (h : j < b) :
    advance a b j (rawTerm a b j,s) = (rawTerm a b (j+1), s+rawTerm a b (j+1)) := by
  unfold advance
  rw [← rawTerm_step h]
  have hp : 0 < stepDen a b j := by unfold stepDen; positivity
  rw [Nat.mul_comm (rawTerm a b (j+1)),Nat.mul_div_cancel_left _ hp]

private def foldTerms (a b n : ℕ) : ℕ × ℕ :=
  (List.range n).foldl (fun acc j => advance a b j acc) (firstTerm a b, firstTerm a b)

private theorem foldTerms_succ (a b n : ℕ) :
    foldTerms a b (n+1) = advance a b n (foldTerms a b n) := by
  rw [foldTerms, List.range_succ, List.foldl_append]
  rfl

private theorem foldTerms_eq (a b n : ℕ) (hn : n ≤ b) :
    foldTerms a b n = (rawTerm a b n, ∑ j ∈ range (n+1), rawTerm a b j) := by
  induction n with
  | zero => simp [foldTerms,firstTerm_eq]
  | succ n ih =>
    rw [foldTerms_succ, ih (by omega), advance_eq (by omega), Finset.sum_range_succ (n := n+1)]

def fastMonomialNumerator (a b : ℕ) : ℕ :=
  (foldTerms a b b).2

theorem fastMonomialNumerator_eq (a b : ℕ) :
    fastMonomialNumerator a b = monomialNumerator a b := by
  rw [fastMonomialNumerator,foldTerms_eq a b b le_rfl,monomialNumerator_eq]
  rfl

end TP144.Qu.Kernel

#print axioms TP144.Qu.Kernel.fastMonomialNumerator_eq
