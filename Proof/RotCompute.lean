module

public import Proof.Balance

@[expose] public section

/-!
Executable reduction on six nonnegative integers. Every step preceding
the final large numerical comparison is checked by the Lean kernel.
-/

namespace TP144.Rot
open Polar Polar.Three
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

/-- The row factorials and their first two decrements. -/
def w6 (a b c x y z : ℕ) : ℤ :=
  let r := 2 * (a+x+y)
  let s := 2 * (b+y+z)
  let t := 2 * (c+z+x)
  let r0 : ℤ := r.factorial
  let s0 : ℤ := s.factorial
  let t0 : ℤ := t.factorial
  let r1 : ℤ := (r-1).factorial
  let s1 : ℤ := (s-1).factorial
  let t1 : ℤ := (t-1).factorial
  3 * (r0*s0*t0)
    - 2 * (2*a*(r1*s0*t0) + 2*b*(r0*s1*t0) + 2*c*(r0*s0*t1))
    + ((2*a*(2*b) - 2*y*(2*y)) * (r1*s1*t0)
    + (2*a*(2*c) - 2*x*(2*x)) * (r1*s0*t1)
    + (2*b*(2*c) - 2*z*(2*z)) * (r0*s1*t1))

noncomputable section

def unitE (k : Cell) : Counts := Finsupp.single k 1
def unitR (i : Fin 3) : Fin 3 →₀ ℕ := Finsupp.single i 1

lemma row_inc (m : Counts) (k : Cell) :
    rows (m + unitE k) = rows m + unitR k.1 := by
  rw [rows_add, unitE, rows_single, unitR]

lemma col_inc (m : Counts) (k : Cell) :
    cols (m + unitE k) = cols m + unitR k.2 := by
  rw [cols_add, unitE, cols_single, unitR]

lemma total_inc (m : Counts) (k : Cell) :
    total (m + unitE k) = total m + 1 := by
  simp only [total, row_inc, unitR]
  rcases k with ⟨i,j⟩
  fin_cases i <;> simp <;> omega

lemma subtract_cell (m : Counts) (k : Cell) (h : m k ≠ 0) :
    m - unitE k + unitE k = m :=
  tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h))

lemma one_formula (m : Counts) (i : Fin 3) (hb : rows m = cols m) (ht : total m = 144) :
    oneFixed i m = (m (i,i) : ℤ) * fact (rows m - unitR i) := by
  unfold oneFixed takeEntry
  by_cases h : m (i,i) = 0
  · simp [h]
  have he := subtract_cell m _ h
  change (m (i,i) : ℤ) * rowFactor 143 (m-unitE (i,i)) = _
  let u := m - unitE (i,i)
  have hu : rows u = cols u := by
    apply add_right_cancel (b := unitR i)
    change rows u + unitR (i,i).1 = cols u + unitR (i,i).2
    rw [← row_inc, ← col_inc, he, hb]
  have hv := total_inc u (i,i)
  rw [he,ht] at hv
  have hr : rows m - unitR i = rows u := by
    have hh := row_inc u (i,i)
    rw [he] at hh
    rw [hh,add_tsub_cancel_right]
  have hn : total u = 143 := by omega
  change (m (i,i) : ℤ) * rowFactor 143 u = _
  rw [rowFactor,ite_eq_left ⟨hu,hn⟩,hr]

lemma dub_formula (m : Counts) (i j k l : Fin 3) (hik : i ≠ k)
    (hs : unitR i + unitR k = unitR j + unitR l)
    (hb : rows m = cols m) (ht : total m = 144) :
    takeEntry (i,j) (takeEntry (k,l) (rowFactor 142)) m =
      (m (i,j) : ℤ) * m (k,l) * fact (rows m - (unitR i + unitR k)) := by
  let u := m - unitE (i,j)
  let v := u - unitE (k,l)
  have hu : u (k,l) = m (k,l) := by simp [u,unitE,hik]
  change (m (i,j) : ℤ) * ((u (k,l) : ℤ) * rowFactor 142 v) = _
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
      _ = _ := by rw [row_inc,row_inc];dsimp;abel
  have hc : cols m = cols v + (unitR j + unitR l) := by
    calc
      _ = cols (v + unitE (k,l) + unitE (i,j)) := by rw [hf,he]
      _ = _ := by rw [col_inc,col_inc];dsimp;abel
  have hd : rows v = cols v := by
    rw [hr,hc,hs] at hb
    exact add_right_cancel hb
  have hn : total v = 142 := by
    have hh : total (v + unitE (k,l) + unitE (i,j)) = 144 := by rw [hf,he,ht]
    rw [total_inc,total_inc] at hh
    omega
  rw [rowFactor,ite_eq_left ⟨hd,hn⟩,hr,add_tsub_cancel_right]

lemma two_formula (m : Counts) (i j : Fin 3) (hij : i ≠ j)
    (hb : rows m = cols m) (ht : total m = 144) :
    twoFixed i j m = ((m (i,i) : ℤ) * m (j,j) - (m (i,j) : ℤ) * m (j,i)) *
      fact (rows m - (unitR i + unitR j)) := by
  rw [twoFixed, dub_formula _ _ _ _ _ hij rfl hb ht, dub_formula _ _ _ _ _ hij
    (add_comm _ _) hb ht, sub_mul]


private lemma c00 : col 0 0 = 0 := by decide +kernel
private lemma c01 : col 0 1 = 2 := by decide +kernel
private lemma c02 : col 0 2 = 1 := by decide +kernel
private lemma c10 : col 1 0 = 1 := by decide +kernel
private lemma c11 : col 1 1 = 0 := by decide +kernel
private lemma c12 : col 1 2 = 2 := by decide +kernel
private lemma c20 : col 2 0 = 2 := by decide +kernel
private lemma c21 : col 2 1 = 1 := by decide +kernel
private lemma c22 : col 2 2 = 0 := by decide +kernel

noncomputable abbrev mx (a b c x y z : ℕ) := assemble a b c x y z y z x

lemma mx_rows (a b c x y z : ℕ) :
    rows (mx a b c x y z) =
    idx (2*(a+x+y)) (2*(b+y+z)) (2*(c+z+x)) := by
  rw [idx_iff]
  simp [mx, assemble, shape, rows_add, rows_single, axis]
  omega

lemma mx_bal (a b c x y z : ℕ) :
    rows (mx a b c x y z) = cols (mx a b c x y z) := by
  rw [mx_rows,eq_comm,idx_iff]
  simp [mx, assemble, shape, cols_add, cols_single, axis, c00,c10,c20,c01,c11,c21,c02,c12,c22]
  omega

theorem weight_w6 (a b c x y z : ℕ) (h0 : a+(b+c)=24) (h1 : x+(y+z)=24) :
    signedWeight (mx a b c x y z) = w6 a b c x y z := by
  have hb := mx_bal a b c x y z
  have ht : total (mx a b c x y z) = 144 := by
    rw [total, mx_rows]
    simp [idx]; omega
  rw [signedWeight, rowFactor, ite_eq_left ⟨hb,ht⟩,one_formula _ _ hb ht, one_formula _ _ hb ht,
    one_formula _ _ hb ht, two_formula _ _ _ (by decide) hb ht,
    two_formula _ _ _ (by decide) hb ht, two_formula _ _ _ (by decide) hb ht]
  have hu := mx_rows a b c x y z
  simp only [hu,fact,Fin.prod_univ_three]
  simp [w6,mx,assemble,shape,idx,unitR,axis,c00,c10,c20,c01,c11,c21,c02,c12,c22]


end

/-- Materialize the values of one recursion level on its triangular grid.
Indices outside that level are never used in the verified sum. -/
def tabulate (n : ℕ) (F : Seq3 ℤ) : Array ℤ :=
  Array.ofFn (n:=625) (fun s => F (s.val%25) (s.val/25) (n-(s.val%25+s.val/25)))

def lookup (a : Array ℤ) (i j _k : ℕ) := a[i+25*j]?.getD 0

lemma lookup_tabulate {n : ℕ} (hn : n ≤ 24) (F : Seq3 ℤ) (i j k : ℕ)
    (h : i + j + k = n) :
    lookup (tabulate n F) i j k = F i j k := by
  have hi : i < 25 := by omega
  rw [lookup, tabulate, Array.getElem?_ofFn, dite_eq_left (show i+25*j < 625 by omega)]
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,
    Nat.add_mul_div_left _ _ (show 0 < 25 by decide), Nat.div_eq_of_lt hi,zero_add,
    Option.getD_some]
  rw [show n-(i+j)=k by omega]

def grid : ℕ → Array ℤ
  | 0 => tabulate 0 (fun _ _ _ => 1)
  | n+1 => tabulate (2*(n+1)) (step (lookup (grid n)))

def matchesOn (n : ℕ) (F G : Seq3 ℤ) : Prop :=
  ∀ i j k, i+j+k=n → F i j k = G i j k

variable {n : ℕ} {F G : Seq3 ℤ}

lemma match_dx (h : matchesOn n F G) : matchesOn (n+1) (dx F) (dx G) := by
  rintro (_|i) j k hk
  · rfl
  · exact h _ _ _ (by omega)

lemma match_dy (h : matchesOn n F G) : matchesOn (n+1) (dy F) (dy G) := by
  rintro i (_|j) k hk
  · rfl
  · exact h _ _ _ (by omega)

lemma match_dz (h : matchesOn n F G) : matchesOn (n+1) (dz F) (dz G) := by
  rintro i j (_|k) hk
  · rfl
  · exact h _ _ _ (by omega)

lemma match_step (h : matchesOn n F G) : matchesOn (n+2) (step F) (step G) := by
  intro i j k hk
  rw [step,step,match_dx (match_dx h) _ _ _ hk,match_dy (match_dy h) _ _ _ hk,
    match_dz (match_dz h) _ _ _ hk,match_dx (match_dy h) _ _ _ hk,
    match_dx (match_dz h) _ _ _ hk,match_dy (match_dz h) _ _ _ hk]

theorem match_grid (n : ℕ) (hn : n ≤ 12) : matchesOn (2*n) (lookup (grid n)) (quartCoeff n) := by
  induction n with
  | zero =>
    intro i j k h
    rw [grid,quartCoeff]
    exact lookup_tabulate (by decide) _ i j k h
  | succ n ih =>
    intro i j k h
    rw [grid,lookup_tabulate (by omega) _ i j k h,quartCoeff]
    exact match_step (ih (by omega)) i j k (by omega)

/-- Full reduced signed numerator, 325 squared contributions. -/
def numerical (u : Array ℤ) : ℤ :=
  diagSum 24 fun a b c =>
    diagSum 24 fun x y z =>
      w6 a b c x y z * (lookup u a b c * lookup u x y z * lookup u y z x)

def answer3 : ℤ := numerical (grid 12)

theorem answer3_eq : answer3 = total325 := by
  unfold answer3 numerical total325
  simp only [diagSum]
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq =>
    Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
  have h0 : p.1 + (q.1+q.2) = 24 := by
    rw [Finset.mem_antidiagonal.mp hq]; exact Finset.mem_antidiagonal.mp hp
  have h1 : u.1 + (v.1+v.2) = 24 := by
    rw [Finset.mem_antidiagonal.mp hv]; exact Finset.mem_antidiagonal.mp hu
  have hg (i j k : ℕ) (h : i+j+k=24) : lookup (grid 12) i j k = Q12 i j k :=
    match_grid 12 (by decide) _ _ _ h
  unfold term
  rw [hg _ _ _ (by omega),hg _ _ _ (by omega),hg _ _ _ (by omega)]
  exact congrArg (fun z : ℤ => z * _) (weight_w6 _ _ _ _ _ _ h0 h1).symm

theorem eval3_answer :
    Eval3 ↔ (answer3 : ℂ) = (val3 : ℂ) * (3 * Nat.factorial 144) := by
  rw [answer3_eq,eval3_total_iff]

theorem signed_three_answer (c t : Bool) :
    (TotalProduct.signedThree (centralZ c t) : ℂ) =
      (answer3 : ℂ) / (3 * Nat.factorial 144) := by
  rw [answer3_eq,signed_three_total]

end TP144.Rot
#print axioms TP144.Rot.eval3_answer
#print axioms TP144.Rot.signed_three_answer

namespace TP144

def RotIntegerCheck : Prop :=
    Rot.answer3 * (4067219218704552348257264566708468675806459346984919513422975739238508903125 : ℤ) =
      (4632260320354932472033501644025779101 : ℤ) * (3 * Nat.factorial 144)

theorem rot_of_check (h : RotIntegerCheck) : Eval3 := by
  unfold RotIntegerCheck at h
  have he := congrArg (fun z : ℤ => (z : ℂ)) h
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at he
  rw [Rot.eval3_answer, val3, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_ofNat,
    div_mul_eq_mul_div, eq_div_iff (by norm_num)]
  exact he

end TP144
#print axioms TP144.rot_of_check

