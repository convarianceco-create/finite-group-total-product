module

public import Proof.WGSpinMoments
public import Mathlib.NumberTheory.Zsqrtd.ToReal

@[expose] public section

/-! Exact coefficient certificates for the fifteen icosahedral half-turn axes. -/

namespace TP144.Qu.Icosahedral.HalfTurn

abbrev Coeff := Zsqrtd 5
abbrev Key := ℕ × ℕ × ℕ
abbrev Entry := Key × Coeff
abbrev Poly := List Entry

def root : Coeff := ⟨0,1⟩

def const (c : Coeff) : Poly := [((0,0,0),c)]
def xVar : Poly := [((1,0,0),1)]
def yVar : Poly := [((0,1,0),1)]
def zVar : Poly := [((0,0,1),1)]

def insertTerm (a : Entry) : Poly → Poly
  | [] => [a]
  | b :: p => if a.1 = b.1 then (b.1,b.2+a.2) :: p else b :: insertTerm a p

def plus (p q : Poly) : Poly := q.foldl (fun r a => insertTerm a r) p
def minus (p q : Poly) : Poly := plus p (q.map fun a => (a.1,-a.2))

def shift (a b : Entry) : Entry :=
  ((a.1.1+b.1.1,a.1.2.1+b.1.2.1,a.1.2.2+b.1.2.2),a.2*b.2)

def times (p q : Poly) : Poly := p.foldl (fun r a => plus r (q.map (shift a))) []

def pow (p : Poly) : ℕ → Poly
  | 0 => const 1
  | n+1 => times (pow p n) p

def rawDiscriminant (a b c : Poly) : Poly :=
  minus (pow (plus (plus a b) c) 2)
    (times (const 4) (plus (plus (times a b) (times a c)) (times b c)))

def rawHalf (x y z : Poly) : Poly :=
  let lo := const (3-root)
  let hi := const (3+root)
  let α := const 2
  let q := rawDiscriminant (times α x) (times hi y) (times lo z)
  let r := rawDiscriminant (times α y) (times hi z) (times lo x)
  let t := rawDiscriminant (times α z) (times hi x) (times lo y)
  times (times (times x y) z) (pow (times (times q r) t) 2)

def rawPolynomial : Poly := rawHalf xVar yVar zVar

def cornerDifference : Poly :=
  minus (times (const 200000) (pow (plus (plus xVar yVar) zVar) 15))
    (rawHalf (plus (plus (times (const 2) xVar) yVar) zVar) yVar zVar)

def centerDifference : Poly :=
  minus (times (const 200000) (pow (plus (plus xVar yVar) zVar) 15))
    (rawHalf (plus yVar zVar) (plus zVar xVar) (plus xVar yVar))

def lowerCoefficient (a : Coeff) : ℤ :=
  1000*a.re + (if 0 ≤ a.im then 2236 else 2237)*a.im

def coefficientsNonnegative (p : Poly) : Bool :=
  p.all (fun a => decide (0 ≤ lowerCoefficient a.2))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem corner_checked : coefficientsNonnegative cornerDifference = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem center_checked : coefficientsNonnegative centerDifference = true := by
  decide +kernel

def halfMomentTerm (a : Entry) : Coeff :=
  a.2 * (oddProduct a.1.1 * oddProduct a.1.2.1 * oddProduct a.1.2.2 : ℕ)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem halfMoment_checked : (rawPolynomial.map halfMomentTerm).sum = 10958609055744000 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem rawPolynomial_degree_checked :
    rawPolynomial.all (fun a => decide (a.1.1+a.1.2.1+a.1.2.2 = 15)) = true := by
  decide +kernel

end TP144.Qu.Icosahedral.HalfTurn

#print axioms TP144.Qu.Icosahedral.HalfTurn.corner_checked
#print axioms TP144.Qu.Icosahedral.HalfTurn.center_checked
#print axioms TP144.Qu.Icosahedral.HalfTurn.halfMoment_checked
#print axioms TP144.Qu.Icosahedral.HalfTurn.rawPolynomial_degree_checked

