module

public import Proof.WGRotationPairCounts
public import Proof.RotCompute

@[expose] public section

/-! The former order-144 grid and integer weight work at every smaller multiplicity. -/

namespace TP144.Rot
open Polar Polar.Three Finset

def uniformGridSum (q : ℕ) : ℤ :=
  let Q := lookup (grid q)
  diagSum (2*q) fun a b c => diagSum (2*q) fun x y z =>
    w6 a b c x y z * (Q a b c * Q x y z * Q y z x)

noncomputable section

private theorem fixedDiag_formula (n : ℕ) (m : Counts) (i : Fin 3)
    (hb : rows m = cols m) (ht : total m = n+2) :
    takeEntry (i,i) (rowFactor (n+1)) m = (m (i,i) : ℤ) * fact (rows m - unitR i) := by
  by_cases h : m (i,i) = 0
  · simp [takeEntry, h]
  let u := m - unitE (i,i)
  have he : u + unitE (i,i) = m := subtract_cell m _ h
  have hu : rows u = cols u := by
    apply add_right_cancel (b := unitR i)
    rw [← row_inc (k := (i,i)), ← col_inc (k := (i,i)), he, hb]
  have hv := total_inc u (i,i)
  rw [he, ht] at hv
  have hr : rows m - unitR i = rows u := by
    rw [← he, row_inc, add_tsub_cancel_right]
  have hn : total u = n+1 := by omega
  change (m (i,i) : ℤ) * rowFactor (n+1) u = _
  rw [rowFactor, ite_eq_left ⟨hu,hn⟩, hr]

private theorem fixedPair_formula (n : ℕ) (m : Counts) (i j k l : Fin 3) (hik : i ≠ k)
    (hs : unitR i + unitR k = unitR j + unitR l)
    (hb : rows m = cols m) (ht : total m = n+2) :
    takeEntry (i,j) (takeEntry (k,l) (rowFactor n)) m =
      (m (i,j) : ℤ) * m (k,l) * fact (rows m - (unitR i + unitR k)) := by
  let u := m - unitE (i,j)
  let v := u - unitE (k,l)
  have hu : u (k,l) = m (k,l) := by simp [u,unitE,hik]
  change (m (i,j) : ℤ) * ((u (k,l) : ℤ) * rowFactor n v) = _
  rw [hu, ← mul_assoc]
  by_cases h : m (i,j) = 0
  · simp [h]
  by_cases h' : m (k,l) = 0
  · simp [h']
  have he : u + unitE (i,j) = m := subtract_cell m _ h
  have hf : v + unitE (k,l) = u := subtract_cell u _ (hu.symm ▸ h')
  have hr : rows m = rows v + (unitR i + unitR k) := by
    calc
      _ = rows (v + unitE (k,l) + unitE (i,j)) := by rw [hf,he]
      _ = _ := by rw [row_inc,row_inc]; dsimp; abel
  have hc : cols m = cols v + (unitR j + unitR l) := by
    calc
      _ = cols (v + unitE (k,l) + unitE (i,j)) := by rw [hf,he]
      _ = _ := by rw [col_inc,col_inc]; dsimp; abel
  have hd : rows v = cols v := by
    rw [hr,hc,hs] at hb
    exact add_right_cancel hb
  have hn : total v = n := by
    have hh : total (v + unitE (k,l) + unitE (i,j)) = n+2 := by rw [hf,he,ht]
    rw [total_inc,total_inc] at hh
    omega
  rw [rowFactor, ite_eq_left ⟨hd,hn⟩, hr, add_tsub_cancel_right]

private theorem traceWeight_w6 (q a b c x y z : ℕ) (hq : 0 < q)
    (h0 : a+(b+c)=2*q) (h1 : x+(y+z)=2*q) :
    traceWeight (12*q-2) (mx a b c x y z) = w6 a b c x y z := by
  let m := mx a b c x y z
  let n := 12*q-2
  have hb : rows m = cols m := mx_bal a b c x y z
  have ht : total m = n+2 := by
    dsimp only [m, n]
    rw [total, mx_rows]
    simp [idx]
    omega
  have hdiag (i : Fin 3) := fixedDiag_formula n m i hb ht
  have hmin (i j : Fin 3) (hij : i ≠ j) :
      takeEntry (i,i) (takeEntry (j,j) (rowFactor n)) m -
        takeEntry (i,j) (takeEntry (j,i) (rowFactor n)) m =
        ((m (i,i) : ℤ) * m (j,j) - (m (i,j) : ℤ) * m (j,i)) *
          fact (rows m - (unitR i + unitR j)) := by
    rw [fixedPair_formula n m i i j j hij rfl hb ht,
      fixedPair_formula n m i j j i hij (add_comm _ _) hb ht, sub_mul]
  change traceWeight n m = _
  unfold traceWeight fixedEntry fixedMinor
  rw [show rowFactor (n+2) m = fact (rows m) by rw [rowFactor, ite_eq_left ⟨hb,ht⟩]]
  rw [hdiag, hdiag, hdiag, hmin 0 1 (by decide), hmin 0 2 (by decide), hmin 1 2 (by decide)]
  have hcol : col 0 0 = 0 ∧ col 1 0 = 1 ∧ col 2 0 = 2 ∧
      col 0 1 = 2 ∧ col 1 1 = 0 ∧ col 2 1 = 1 ∧
      col 0 2 = 1 ∧ col 1 2 = 2 ∧ col 2 2 = 0 := by decide +kernel
  obtain ⟨c00,c10,c20,c01,c11,c21,c02,c12,c22⟩ := hcol
  have hm := mx_rows a b c x y z
  change rows m = _ at hm
  simp only [hm, fact, Fin.prod_univ_three]
  simp [m,w6,assemble,shape,idx,unitR,axis,c00,c10,c20,c01,c11,c21,c02,c12,c22]

theorem uniformGridSum_eq (q : ℕ) (hq₀ : 0 < q) (hq : q ≤ 12) :
    uniformGridSum q = uniformTraceSum q (12*q-2) := by
  unfold uniformGridSum uniformTraceSum
  simp only [diagSum]
  refine sum_congr rfl fun p hp => sum_congr rfl fun a ha =>
    sum_congr rfl fun u hu => sum_congr rfl fun x hx => ?_
  have h0 : p.1 + (a.1+a.2) = 2*q := by rw [mem_antidiagonal.mp ha]; exact mem_antidiagonal.mp hp
  have h1 : u.1 + (x.1+x.2) = 2*q := by rw [mem_antidiagonal.mp hx]; exact mem_antidiagonal.mp hu
  have hg (i j k : ℕ) (h : i+j+k=2*q) : lookup (grid q) i j k = quartCoeff q i j k :=
    match_grid q hq _ _ _ h
  rw [hg _ _ _ (by omega), hg _ _ _ (by omega), hg _ _ _ (by omega)]
  change _ = traceWeight (12*q-2) (mx p.1 a.1 a.2 u.1 x.1 x.2) * _
  rw [traceWeight_w6 q _ _ _ _ _ _ hq₀ h0 h1]

end
end TP144.Rot

#print axioms TP144.Rot.uniformGridSum_eq
