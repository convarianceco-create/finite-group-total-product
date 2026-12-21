module

public import Proof.RotationCounts

@[expose] public section

/-!
# A triangular recurrence for the three quartic blocks

Exponents are stored halved. The antidiagonal index n=24 has 325 triples,
including all faces of the triangle.
-/

noncomputable section
namespace TP144.Rot
open Polar Polar.Three MvPolynomial TotalProduct Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

def step (F : Seq3 ℤ) : Seq3 ℤ :=
  fun i j k =>
    dx (dx F) i j k + dy (dy F) i j k + dz (dz F) i j k -
      2 * (dx (dy F) i j k + dx (dz F) i j k + dy (dz F) i j k)

def quartCoeff : ℕ → Seq3 ℤ
  | 0 => fun _ _ _ => 1
  | n+1 => step (quartCoeff n)

def triPoly (a b c : Forms) (n : ℕ) (F : Seq3 ℤ) : Forms :=
  diagSum n fun i j k => C (F i j k : ℂ) * (a^2)^i * (b^2)^j * (c^2)^k

variable (a b c : Forms) (n : ℕ) (F : Seq3 ℤ)

lemma tri_dx :
    triPoly a b c (n+1) (dx F) = a^2 * triPoly a b c n F := by
  rw [triPoly, diagSum, Finset.Nat.sum_antidiagonal_succ]
  simp only [dx, Int.cast_zero, map_zero, zero_mul, sum_const_zero, zero_add, triPoly,
    diagSum, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [pow_succ]
  ring

lemma tri_dy :
    triPoly a b c (n+1) (dy F) = b^2 * triPoly a b c n F := by
  rw [triPoly, diagSum, Finset.Nat.sum_antidiagonal_succ']
  simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, sum_singleton,
    dy, Int.cast_zero, map_zero, zero_mul, zero_add, triPoly, diagSum, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [pow_succ]
  ring

lemma tri_dz :
    triPoly a b c (n+1) (dz F) = c^2 * triPoly a b c n F := by
  rw [triPoly, diagSum, Finset.Nat.sum_antidiagonal_succ']
  simp only [Finset.Nat.sum_antidiagonal_succ', Finset.Nat.antidiagonal_zero, sum_singleton,
    dz, Int.cast_zero, map_zero, zero_mul, zero_add, triPoly, diagSum, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [pow_succ]
  ring

lemma tri_step :
    triPoly a b c (n+2) (step F) =
      quartic a b c * triPoly a b c n F := by
  have h : triPoly a b c (n+2) (step F) =
      triPoly a b c (n+2) (dx (dx F)) +
      triPoly a b c (n+2) (dy (dy F)) +
      triPoly a b c (n+2) (dz (dz F)) -
        2 * (triPoly a b c (n+2) (dx (dy F)) +
          triPoly a b c (n+2) (dx (dz F)) +
          triPoly a b c (n+2) (dy (dz F))) := by
    simp only [triPoly, diagSum, step, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, map_sub,
      map_add, map_mul, map_ofNat]
    ring
  rw [h]
  simp only [tri_dx, tri_dy, tri_dz, quartic]
  ring

theorem quart_pow :
    (quartic a b c)^n = triPoly a b c (2*n) (quartCoeff n) := by
  induction n with
  | zero => simp [triPoly, quartCoeff, sum_zero]
  | succ n ih => rw [pow_succ', ih, quartCoeff, Nat.mul_succ, tri_step]

def axis (s : ZMod 3) (i : Fin 3) : Cell := (i, col i s)
def shape (s : ZMod 3) (i j k : ℕ) : Counts :=
  Finsupp.single (axis s 0) (2*i) +
  Finsupp.single (axis s 1) (2*j) +
  Finsupp.single (axis s 2) (2*k)

abbrev Q12 := quartCoeff 12

def block (s : ZMod 3) : Forms :=
  (quartic (x s 0) (x s 1) (x s 2))^12

theorem block_eq (s : ZMod 3) :
    block s = diagSum 24 fun i j k => monomial (shape s i j k) (Q12 i j k : ℂ) := by
  rw [block, quart_pow, triPoly]
  refine congrArg (diagSum (R:=Forms) 24) ?_
  funext i j k
  simp only [shape, monomial_add_single, C_mul_X_pow_eq_monomial, ← pow_mul, x, axis, Q12]

theorem blocks_eq : blocks = block 0 * block 1 * block 2 := by
  rw [blocks]
  change ∏ s : ZMod 3, block s = _
  rw [← (ZMod.finEquiv 3).toEquiv.prod_comp block, Fin.prod_univ_three]
  rfl

end TP144.Rot
#print axioms TP144.Rot.block_eq
#print axioms TP144.Rot.blocks_eq
