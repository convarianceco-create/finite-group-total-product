module

public import Proof.Witness
public import Proof.Coset

@[expose] public section

/-! Relabelling without an isomorphism.
All four witness groups carry exactly the same label-by-label product distribution.
The central lift occurs 72 times, hence contributes u^72 = 1.
The high digit of P does not change the quaternion action.
-/

namespace TP144

open TotalProduct
open scoped Classical

noncomputable section
variable {c t : Bool}

/-- Forget both extension coordinates. There are six copies of every label. -/
def label (x : W c t) : Q × ZMod 3 := ⟨x.left.q, x.right.lo⟩

/-- A recursion on 24 labels. The index is the running rotation. -/
def foldWord : List (Q × ZMod 3) → Q × ZMod 3
  | [] => (1,0)
  | x :: xs => let w := foldWord xs; (x.1 * turn x.2 w.1, x.2 + w.2)

def clear (x : W c t) : W c t := ⟨⟨x.left.q,false⟩,x.right⟩

def digit (x : W c t) : ℕ := x.left.bit.toNat

theorem split_letter (c t : Bool) : ∀ x : W c t, x = u c t ^ digit x * clear x := by
  cases c <;> cases t <;> decide +kernel

theorem move_u (x : W c t) (k : ℕ) : x * u c t ^ k = u c t ^ k * x := by
  exact (show Commute x (u c t) from u_comm c t x).pow_right k

theorem split_prod (l : List (W c t)) :
    l.prod = u c t ^ (l.map digit).sum * (l.map clear).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.prod_cons, ih, List.map_cons, List.sum_cons, pow_add, List.map_cons, List.prod_cons]
    conv => lhs; arg 1; rw [split_letter c t x]
    simp only [mul_assoc]
    rw [← mul_assoc (clear x), move_u, mul_assoc]

theorem label_prod (l : List (W c t)) :
    label (l.map clear).prod = foldWord (l.map label) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,List.prod_cons,List.map_cons,foldWord,← ih]
    change (x.left.q * turn x.right.lo (l.map clear).prod.left.q * sign t false _,
      x.right.lo + (l.map clear).prod.right.lo) =
        (x.left.q * turn x.right.lo (l.map clear).prod.left.q, x.right.lo + (l.map clear).prod.right.lo)
    rw [show ∀ b, sign t false b = 1 by cases t <;> intro b <;> rfl, mul_one]

theorem sum_digit (e : Ordering (W c t)) :
    ((List.ofFn fun i => e i).map digit).sum = 72 := by
  rw [List.map_ofFn, List.sum_ofFn]
  have h : ∑ x : W c t, digit x = 72 := by
    cases c <;> cases t <;> decide +kernel
  exact (Fintype.sum_equiv e _ digit fun _ => rfl).trans h

theorem outcome_label (e : Ordering (W c t)) :
    label (outcome e) = foldWord ((List.ofFn fun i => e i).map label) := by
  unfold outcome
  rw [split_prod, sum_digit, show 72 = 4*18 by rfl, pow_mul, u_four, one_pow, one_mul, label_prod]

theorem outcome_emb (e : Ordering (W c t)) :
    outcome e = emb c t (foldWord ((List.ofFn fun i => e i).map label)).1 := by
  rw [← outcome_label]
  have h := (allowed_even (G := W c t) (by rw [card_commutator]; exact ⟨4,rfl⟩)
    _).mp (outcome_allowed e)
  rw [derived_eq] at h
  obtain ⟨q,hq⟩ := h
  rw [← hq]
  rfl

def labelsEquiv (c t d s : Bool) : W c t ≃ W d s where
  toFun x := ⟨⟨x.left.q,x.left.bit⟩,⟨x.right.lo,x.right.hi⟩⟩
  invFun x := ⟨⟨x.left.q,x.left.bit⟩,⟨x.right.lo,x.right.hi⟩⟩

def ordersEquiv (c t d s : Bool) : Ordering (W c t) ≃ Ordering (W d s) :=
  (finCongr (Fintype.card_congr (labelsEquiv c t d s))).equivCongr (labelsEquiv c t d s)

theorem label_list (d s : Bool) (n m : ℕ) (h : n = m) (e : Fin n ≃ W c t) :
    (List.ofFn fun i => ((finCongr h).equivCongr (labelsEquiv c t d s) e) i).map label =
    (List.ofFn fun i => e i).map label := by
  subst m
  rw [List.map_ofFn, List.map_ofFn]
  rfl

theorem outcome_equiv (d s : Bool) (e : Ordering (W c t)) :
    outcome (ordersEquiv c t d s e) = labelsEquiv c t d s (outcome e) := by
  rw [outcome_emb, outcome_emb]
  unfold ordersEquiv
  rw [label_list]
  rfl

theorem ways_equiv (d s : Bool) (x : W c t) :
    ways x = ways (labelsEquiv c t d s x) := by
  rw [ways_sum, ways_sum]
  apply Fintype.sum_equiv (ordersEquiv c t d s)
  intro e
  simp only [outcome_equiv, (labelsEquiv c t d s).injective.eq_iff]

theorem prob_equiv (d s : Bool) (x : W c t) :
    prob x = prob (labelsEquiv c t d s x) := by
  unfold prob
  rw [ways_equiv d s x, card, card]

theorem prob_one_eq (c t : Bool) :
    prob (1 : W c t) = prob (1 : W false false) :=
  prob_equiv false false (1 : W c t)

theorem prob_z_eq (c t : Bool) :
    prob (centralZ c t) = prob (centralZ false false) :=
  prob_equiv false false (centralZ c t)

/-- Number the 144 letters by 24 labels with six independent copy indices. -/
abbrev Labels := Q × ZMod 3
abbrev Copies := Bool × ZMod 3

def indexEquiv (c t : Bool) : W c t ≃ Labels × Copies where
  toFun x := (label x, x.left.bit, x.right.hi)
  invFun a := ⟨⟨a.1.1,a.2.1⟩,⟨a.1.2,a.2.2⟩⟩

theorem card_labels : Fintype.card Labels = 24 := by decide +kernel
theorem card_copies : Fintype.card Copies = 6 := by decide +kernel

def copiesEquiv (c t : Bool) (l : Labels) : {x : W c t // label x = l} ≃ Copies where
  toFun x := (x.val.left.bit,x.val.right.hi)
  invFun a := ⟨(indexEquiv c t).symm (l,a),rfl⟩
  left_inv x := by
    apply Subtype.ext
    change (indexEquiv c t).symm (l,_) = _
    exact congrArg (fun a => (indexEquiv c t).symm (a, x.val.left.bit, x.val.right.hi)) x.property.symm
  right_inv _ := rfl

theorem card_fiber (c t : Bool) (l : Labels) :
    Nat.card {x : W c t // label x = l} = 6 := by
  rw [Nat.card_congr (copiesEquiv c t l), Nat.card_eq_fintype_card, card_copies]

def compressed (q : Q) : ℕ :=
  ∑ e : Ordering (Labels × Copies),
    if (foldWord ((List.ofFn fun i => e i).map Prod.fst)).1 = q then 1 else 0

theorem index_list (n m : ℕ) (h : n = m) (e : Fin n ≃ W c t) :
    (List.ofFn fun i => ((finCongr h).equivCongr (indexEquiv c t) e) i).map Prod.fst =
    (List.ofFn fun i => e i).map label := by
  subst m
  rw [List.map_ofFn, List.map_ofFn]
  rfl

theorem ways_compressed (c t : Bool) (q : Q) : ways (emb c t q) = compressed q := by
  rw [ways_sum, compressed]
  apply Fintype.sum_equiv ((finCongr (Fintype.card_congr (indexEquiv c t))).equivCongr (indexEquiv c t))
  intro e
  rw [outcome_emb,index_list]
  simp only [(emb_inj c t).eq_iff]

theorem point_equiv (d s : Bool) (x : W c t) :
    point x = point (labelsEquiv c t d s x) := by
  unfold point
  rw [prob_equiv d s x,card_commutator,card_commutator]

theorem D_le_equiv (c t d s : Bool) : D (W c t) ≤ D (W d s) := by
  apply D_le.mpr
  intro x hx
  rw [allowed_even (by rw [card_commutator]; exact ⟨4,rfl⟩),derived_eq] at hx
  obtain ⟨q,rfl⟩ := hx
  rw [point_equiv d s]
  apply point_le
  rw [allowed_even (by rw [card_commutator]; exact ⟨4,rfl⟩)]
  exact emb_mem d s q

theorem D_equiv (c t d s : Bool) : D (W c t) = D (W d s) :=
  le_antisymm (D_le_equiv c t d s) (D_le_equiv d s c t)

end

end TP144
