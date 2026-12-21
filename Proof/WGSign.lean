module

public import Proof.WGProduct

@[expose] public section

/-! Sign removal in the uniform ordering, directly on the 24-label recursion. -/

namespace TP144
open QuaternionGroup TotalProduct
open scoped Classical
noncomputable section

abbrev Symbol := (Bool × Bool) × ZMod 3
abbrev Dup := Bool × Copies

def symbolQ : Bool × Bool → Q
  | (false,false) => a 0
  | (false,true) => a 1
  | (true,false) => xa 0
  | (true,true) => xa 3

def unsigned : Q → Bool × Bool
  | .a v => (false, v.val % 2 == 1)
  | .xa v => (true, v.val % 2 == 1)

def neg : Q → Bool
  | .a v => v.val ≥ 2
  | .xa v => v.val = 1 ∨ v.val = 2

def toSym (l : Labels) : Symbol := (unsigned l.1,l.2)
def rep (s : Symbol) : Labels := (symbolQ s.1,s.2)

def flip (x : Q) (b : Bool) : Q := (a 2 : Q) ^ b.toNat * x

theorem sign_Q : ∀ q : Q, q = flip (symbolQ (unsigned q)) (neg q) := by decide +kernel

theorem symbolQ_unsigned :
    ∀ (s : Bool × Bool) (b : Bool), unsigned (flip (symbolQ s) b) = s := by decide +kernel

theorem symbolQ_neg :
    ∀ (s : Bool × Bool) (b : Bool), neg (flip (symbolQ s) b) = b := by decide +kernel

def miniEquiv : (Labels × Copies) ≃ Symbol × Dup where
  toFun x := (toSym x.1,neg x.1.1,x.2)
  invFun x := ((flip (symbolQ x.1.1) x.2.1,x.1.2),x.2.2)
  left_inv := by
    rintro ⟨⟨q,i⟩,d⟩
    exact congrArg (fun w => ((w,i),d)) (sign_Q q).symm
  right_inv := by
    rintro ⟨⟨s,i⟩,b,d⟩
    change ((unsigned (flip (symbolQ s) b),i),neg (flip (symbolQ s) b),d) = _
    rw [symbolQ_unsigned,symbolQ_neg]

theorem card_symbol : Fintype.card Symbol = 12 := by decide +kernel
theorem card_dup : Fintype.card Dup = 12 := by decide +kernel

theorem turn_minus : ∀ i, turn i (a 2) = a 2 := by decide +kernel
theorem minus_comm : ∀ x : Q, x * a 2 = a 2 * x := by decide +kernel

theorem turn_minus_pow (i : ZMod 3) (n : ℕ) :
    turn i ((a 2 : Q)^n) = (a 2 : Q)^n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (show ∀ j, turn j 1 = 1 by decide +kernel) i
  | succ n ih => rw [pow_succ, turn_mul, ih, turn_minus]

def signDigit (l : Labels) : ℕ := (neg l.1).toNat

theorem sign_fold (l : List Labels) :
    foldWord l =
      ((a 2 : Q) ^ (l.map signDigit).sum * (foldWord (l.map (rep ∘ toSym))).1,
       (foldWord (l.map (rep ∘ toSym))).2) := by
  induction l with
  | nil => simp [foldWord]
  | cons x l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,pow_add,foldWord,ih,foldWord]
    apply Prod.ext
    · dsimp only
      rw [turn_mul,turn_minus_pow]
      have hq : x.1 = (a 2 : Q) ^ signDigit x * (rep (toSym x)).1 := sign_Q x.1
      have hc : Commute (rep (toSym x)).1 ((a 2 : Q) ^ (l.map signDigit).sum) :=
        (show Commute (rep (toSym x)).1 (a 2) from minus_comm _).pow_right _
      rw [hq, mul_assoc, ← mul_assoc (rep (toSym x)).1, hc.eq]
      simp only [Function.comp_apply,mul_assoc]
      rfl
    · rfl

theorem sign_sum (e : Ordering (Labels × Copies)) :
    (((List.ofFn fun i => e i).map Prod.fst).map signDigit).sum = 72 := by
  rw [List.map_ofFn,List.map_ofFn,List.sum_ofFn]
  have h : ∑ x : Labels × Copies, signDigit x.1 = 72 := by decide +kernel
  exact (Fintype.sum_equiv e _ (fun x => signDigit x.1) fun _ => rfl).trans h

def miniCount (q : Q) : ℕ :=
  ∑ e : Ordering (Symbol × Dup),
    if (foldWord ((List.ofFn fun i => e i).map (fun p => rep p.1))).1 = q then 1 else 0

theorem mini_list (n m : ℕ) (h : n = m) (e : Fin n ≃ Labels × Copies) :
    (List.ofFn fun i => ((finCongr h).equivCongr miniEquiv e) i).map (fun p => rep p.1) =
    ((List.ofFn fun i => e i).map Prod.fst).map (rep ∘ toSym) := by
  subst m
  rw [List.map_ofFn,List.map_ofFn,List.map_ofFn]
  rfl

theorem ways_mini (c t : Bool) (q : Q) : ways (emb c t q) = miniCount q := by
  rw [ways_compressed,compressed,miniCount]
  apply Fintype.sum_equiv ((finCongr (Fintype.card_congr miniEquiv)).equivCongr miniEquiv)
  intro e
  rw [mini_list,sign_fold,sign_sum,show (a 2 : Q)^72 = 1 by decide +kernel,one_mul]

end
end TP144
