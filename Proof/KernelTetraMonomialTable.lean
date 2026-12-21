module

public import Proof.KernelTetraTermRecurrence

@[expose] public section

/-! Fixed-width rows for the integer monomial moments. -/
namespace TP144.Qu.Kernel

abbrev MonomialRow := Array (Array ℕ)

def makeMonomialBlock (a block : ℕ) : Array ℕ :=
  Array.ofFn (fun j : Fin 16 => fastMonomialNumerator a (16*block+j.val))

def makeMonomialRow (a blocks : ℕ) : MonomialRow :=
  Array.ofFn (fun i : Fin blocks => makeMonomialBlock a i.val)

def readMonomialRow (a : ℕ) (data : MonomialRow) (b : ℕ) : ℕ :=
  if b / 16 < data.size then ((data[b/16]?.getD #[])[b%16]?).getD 0
  else fastMonomialNumerator a b

theorem readMonomialRow_ofFn (a blocks b : ℕ) :
    readMonomialRow a (makeMonomialRow a blocks) b = monomialNumerator a b := by
  rw [← fastMonomialNumerator_eq]
  by_cases h : b/16 < blocks
  · have hi : b%16 < 16 := by omega
    simp [readMonomialRow,makeMonomialRow,makeMonomialBlock,h,hi,Nat.div_add_mod]
  · simp [readMonomialRow,makeMonomialRow,h]

theorem readMonomialRow_checked {a blocks : ℕ} {data : MonomialRow}
    (hdata : makeMonomialRow a blocks = data) (b : ℕ) :
    readMonomialRow a data b = monomialNumerator a b := by
  rw [← hdata, readMonomialRow_ofFn]

end TP144.Qu.Kernel

#print axioms TP144.Qu.Kernel.readMonomialRow_checked
