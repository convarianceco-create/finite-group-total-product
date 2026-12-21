module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The six monomials in the seventh-root block for the cyclic order-21 model. -/
namespace TP144.Rot

def seventhBlock {R : Type*} [CommRing R] (x y z : R) : R :=
  x^7 + y^7 + z^7 + 7*(x^4*y*z^2 + x^2*y^4*z + x*y^2*z^4)

theorem product_seventh_weights {R : Type*} [CommRing R] (r x y z : R)
    (h₇ : r^7 = 1) (hgeom : 1 + r + r^2 + r^3 + r^4 + r^5 + r^6 = 0) :
    (∏ i : Fin 7, (r^i.val * x + r^(2*i.val) * y + r^(4*i.val) * z)) =
      seventhBlock x y z := by
  let u := r + r^6
  let v := r^2 + r^5
  let w := r^4 + r^3
  have hu : u^2 = v+2 := by dsimp [u,v]; linear_combination (2+r^5)*h₇
  have hv : v^2 = w+2 := by dsimp [v,w]; linear_combination (2+r^3)*h₇
  have hw : w^2 = u+2 := by dsimp [w,u]; linear_combination (2+r)*h₇
  have huv : u*v = u+w := by dsimp [u,v,w]; linear_combination (r+r^4)*h₇
  have hvw : v*w = u+v := by dsimp [u,v,w]; linear_combination (r+r^2)*h₇
  have hwu : w*u = v+w := by dsimp [u,v,w]; linear_combination (r^2+r^3)*h₇
  have hsum : u+v+w = -1 := by dsimp [u,v,w]; linear_combination hgeom
  have hsym : u*v+v*w+w*u = -2 := by linear_combination huv+hvw+hwu+2*hsum
  have hprod : u*v*w = 1 := by
    rw [huv, add_mul, ← pow_two, hw, mul_comm u w, hwu]
    linear_combination hsum
  have hplus : u^2*v+v^2*w+w^2*u = 3 := by
    linear_combination v*hu+w*hv+u*hw+hu+hv+hw+3*hsum
  have hminus : u*v^2+v*w^2+w*u^2 = -4 := by
    linear_combination (u+v+w)*hsym-2*hsum-hplus-3*hprod
  have hcube : u^3+v^3+w^3+3*u*v*w = -1 := by
    linear_combination u*hu+v*hv+w*hw+hsym+2*hsum+3*hprod
  have hcross : (u+v+w)^2-(u*v+v*w+w*u) = 3 := by
    linear_combination (u+v+w-1)*hsum-hsym
  have hm (n : ℕ) : r^n = r^(n%7) := by
    conv_lhs => rw [← Nat.mod_add_div n 7, pow_add, pow_mul, h₇, one_pow, mul_one]
  let A := x^2+y^2+z^2
  let p := x*y
  let q := y*z
  let s := x*z
  let L (i : ℕ) := r^i*x + r^(2*i)*y + r^(4*i)*z
  have h16 : L 1 * L 6 = A + u*p + v*q + w*s := by
    dsimp [L,A,u,v,w,p,q,s]
    ring_nf
    norm_num only [hm 7, hm 8, hm 10, hm 13, hm 14, hm 16, hm 25, hm 26, hm 28,
      Nat.reduceMod, pow_zero, pow_one, one_mul, mul_one]
    ring
  have h25 : L 2 * L 5 = A + v*p + w*q + u*s := by
    dsimp [L,A,u,v,w,p,q,s]
    ring_nf
    norm_num only [hm 7, hm 9, hm 12, hm 13, hm 14, hm 18, hm 22, hm 24, hm 28,
      Nat.reduceMod, pow_zero, pow_one, one_mul, mul_one]
    ring
  have h43 : L 4 * L 3 = A + w*p + u*q + v*s := by
    dsimp [L,A,u,v,w,p,q,s]
    ring_nf
    norm_num only [hm 7, hm 10, hm 11, hm 14, hm 16, hm 19, hm 20, hm 22, hm 28,
      Nat.reduceMod, pow_zero, pow_one, one_mul, mul_one]
    ring
  have hsplit : (∏ i : Fin 7, L i.val) = L 0 * (L 1 * L 6) * (L 2 * L 5) * (L 4 * L 3) := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero]
    change L 0 * (L 1 * (L 2 * (L 3 * (L 4 * (L 5 * (L 6 * 1)))))) = _
    ring
  change (∏ i : Fin 7, L i.val) = _
  rw [hsplit, h16, h25, h43]
  have hmul :
      (A + u*p + v*q + w*s) * (A + v*p + w*q + u*s) * (A + w*p + u*q + v*s) =
        A^3 + A^2 * (u+v+w) * (p+q+s) +
        A * ((u*v+v*w+w*u)*(p^2+q^2+s^2) + ((u+v+w)^2-(u*v+v*w+w*u))*(p*q+q*s+s*p)) +
        u*v*w*(p^3+q^3+s^3) + (u^2*v+v^2*w+w^2*u)*(p^2*q+q^2*s+s^2*p) +
        (u*v^2+v*w^2+w*u^2)*(p^2*s+q^2*p+s^2*q) + (u^3+v^3+w^3+3*u*v*w)*p*q*s := by
    ring
  rw [mul_assoc (L 0), mul_assoc (L 0), hmul,
    hcross, hsum, hsym, hcube, hprod, hplus, hminus]
  simp [L, A, p, q, s, seventhBlock]
  ring

end TP144.Rot

#print axioms TP144.Rot.product_seventh_weights
