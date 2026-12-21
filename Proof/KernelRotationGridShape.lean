module

public import Proof.RotCompute

@[expose] public section

/-! The same recurrence with rows indexed separately in the kernel evaluator. -/
namespace TP144.Rot
open Polar.Three

abbrev RowTable := Array (Array ℤ)

def lookupRows (u : RowTable) (i j _k : ℕ) : ℤ :=
  ((u[j]?.getD #[])[i]?).getD 0

def tabulateRows (n : ℕ) (f : Seq3 ℤ) : RowTable :=
  Array.ofFn (fun j : Fin 25 =>
    Array.ofFn (fun i : Fin 25 => f i.val j.val (n-(i.val+j.val))))

theorem lookupRows_tabulate {n : ℕ} (hn : n ≤ 24)
    (f : Seq3 ℤ) (i j k : ℕ) (h : i+j+k = n) :
    lookupRows (tabulateRows n f) i j k = f i j k := by
  have hi : i < 25 := by omega
  have hj : j < 25 := by omega
  simp only [lookupRows,tabulateRows,Array.getElem?_ofFn,dite_eq_left hj,
    Option.getD_some,dite_eq_left hi]
  rw [show n-(i+j)=k by omega]

def evaluateGrid : ℕ → RowTable
  | 0 => tabulateRows 0 (fun _ _ _ => 1)
  | n+1 => tabulateRows (2*(n+1)) (step (lookupRows (evaluateGrid n)))

theorem evaluateGrid_matches (n : ℕ) (h : n ≤ 12) :
    matchesOn (2*n) (lookupRows (evaluateGrid n)) (quartCoeff n) := by
  induction n with
  | zero =>
    intro i j k hh
    rw [evaluateGrid,quartCoeff]
    exact lookupRows_tabulate (by decide) _ i j k hh
  | succ n ih =>
    intro i j k hh
    rw [evaluateGrid,lookupRows_tabulate (by omega) _ i j k hh,quartCoeff]
    exact match_step (ih (by omega)) i j k (by omega)

theorem lookupRows_evaluateGrid {n i j k : ℕ} (hn : n ≤ 12) (h : i+j+k = 2*n) :
    lookupRows (evaluateGrid n) i j k = lookup (grid n) i j k :=
  (evaluateGrid_matches n hn i j k h).trans (match_grid n hn i j k h).symm

end TP144.Rot

#print axioms TP144.Rot.lookupRows_evaluateGrid
