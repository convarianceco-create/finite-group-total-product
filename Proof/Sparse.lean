module

public import Std.Data.HashMap.Lemmas
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Executable integer polynomials in four variables and their denotation.
No trust in the evaluation of particular coefficients is used here. -/
namespace Four
open Std MvPolynomial

abbrev Key := ℕ × ℕ × ℕ × ℕ
abbrev Entry := Key × ℤ
abbrev Poly := HashMap Key ℤ
abbrev F := MvPolynomial (Fin 4) ℂ
def get (p : Poly) (k : Key) : ℤ := p[k]?.getD 0

noncomputable def dec (k : Key) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![k.1,k.2.1,k.2.2.1,k.2.2.2]
noncomputable def enc (e : Fin 4 →₀ ℕ) : Key := (e 0,e 1,e 2,e 3)

theorem dec_enc (e : Fin 4 →₀ ℕ) : dec (enc e) = e := by
  ext i; fin_cases i <;> simp [dec,enc]
theorem enc_dec (k : Key) : enc (dec k) = k := by
  simp [dec,enc]
theorem dec_add (k l : Key) : dec (k+l) = dec k + dec l := by
  ext i; fin_cases i <;> simp [dec, Prod.fst_add, Prod.snd_add]

noncomputable def atom (a : Entry) : F := monomial (dec a.1) (a.2:ℂ)
noncomputable def val (p : Poly) : F := (p.toList.map atom).sum

private theorem nd (p : Poly) : p.toList.Nodup :=
  List.Nodup.of_map Prod.fst (by rw [HashMap.map_fst_toList_eq_keys]; exact HashMap.nodup_keys)

theorem coeff_val (p : Poly) (k : Key) : (val p).coeff (dec k) = (get p k : ℂ) := by
  unfold val get
  rw [← List.sum_toFinset atom (nd p), coeff_sum]
  have hi : Function.Injective dec := Function.LeftInverse.injective enc_dec
  cases h : p[k]? with
  | none =>
    simp only [Option.getD_none,Int.cast_zero]
    refine Finset.sum_eq_zero fun ⟨u,v⟩ hm => ?_
    have hg : p[u]? = some v := HashMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_toFinset.mp hm)
    have hn : u ≠ k := by rintro rfl; rw [h] at hg; contradiction
    simp [atom, hi.eq_iff, hn]
  | some z =>
    have hm : (k,z) ∈ p.toList.toFinset :=
      List.mem_toFinset.mpr (HashMap.mem_toList_iff_getElem?_eq_some.mpr h)
    rw [Finset.sum_eq_single_of_mem _ hm]
    · simp [atom]
    rintro ⟨u,v⟩ hv hn
    have hg : p[u]? = some v := HashMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_toFinset.mp hv)
    have hu : u ≠ k := by
      intro he
      subst u
      rw [h] at hg
      exact hn (Prod.ext rfl (Option.some.inj hg).symm)
    simp [atom,hi.eq_iff,hu]

def bump (p : Poly) (k : Key) (z : ℤ) : Poly := p.insert k (get p k + z)
theorem val_empty : val ∅ = 0 := by simp [val]
theorem val_bump (p : Poly) (k : Key) (z : ℤ) :
    val (bump p k z) = val p + atom (k,z) := by
  apply MvPolynomial.ext
  intro m
  obtain ⟨u,rfl⟩ := (Function.RightInverse.surjective dec_enc) m
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_val, coeff_val]
  have hi : Function.Injective dec := Function.LeftInverse.injective enc_dec
  by_cases he : k = u <;> simp [bump, get, HashMap.getElem?_insert, atom, hi.eq_iff, he]

def single (k : Key) (z : ℤ) : Poly := bump ∅ k z
def accumulate (p : Poly) (a : Entry) : Poly := bump p a.1 a.2
def plus (p q : Poly) : Poly := q.toList.foldl accumulate p
def shift (a : Entry) (p : Poly) (b : Entry) : Poly :=
  bump p (a.1+b.1) (a.2*b.2)
def addMul (p q r : Poly) : Poly :=
  let l := r.toList
  q.toList.foldl (fun b a => l.foldl (shift a) b) p
def times (q r : Poly) : Poly := addMul ∅ q r
def pow (q : Poly) : ℕ → Poly
  | 0 => single (0,0,0,0) 1
  | n+1 => times (pow q n) q

theorem val_single (k : Key) (z : ℤ) : val (single k z) = atom (k,z) := by
  rw [single, val_bump, val_empty, zero_add]

theorem val_plus (p q : Poly) : val (plus p q) = val p + val q := by
  suffices h : ∀ l : List Entry, ∀ r, val (l.foldl accumulate r) =
      val r + (l.map atom).sum from h q.toList p
  intro l
  induction l with
  | nil => intro; simp
  | cons a l ih => intro; simp only [List.foldl_cons, ih, accumulate, val_bump, List.map_cons,
      List.sum_cons, add_assoc]

theorem val_shift (p : Poly) (a : Entry) (l : List Entry) :
    val (l.foldl (shift a) p) = val p + atom a * (l.map atom).sum := by
  induction l generalizing p with
  | nil => simp
  | cons b l ih =>
    rw [List.foldl_cons, ih, shift, val_bump, List.map_cons, List.sum_cons, mul_add, add_assoc]
    simp [atom, dec_add, monomial_mul_monomial]

theorem val_addMul (p q r : Poly) : val (addMul p q r) = val p + val q * val r := by
  suffices h : ∀ l : List Entry, ∀ s : Poly,
      val (l.foldl (fun b a => r.toList.foldl (shift a) b) s) =
       val s + (l.map atom).sum * val r from h q.toList p
  intro l
  induction l with
  | nil => intro; simp
  | cons a l ih =>
    intro s
    rw [List.foldl_cons, ih, val_shift, List.map_cons, List.sum_cons, add_mul, add_assoc]
    rfl

theorem val_times (p q : Poly) : val (times p q) = val p * val q := by
  rw [times,val_addMul,val_empty,zero_add]

theorem val_pow (p : Poly) (n : ℕ) : val (pow p n) = val p ^ n := by
  induction n with
  | zero =>
    have he : dec (0,0,0,0) = 0 := by ext i; fin_cases i <;> simp [dec]
    simp [pow,val_single,atom,he]
  | succ n ih => rw [pow,val_times,ih,pow_succ]

end Four
