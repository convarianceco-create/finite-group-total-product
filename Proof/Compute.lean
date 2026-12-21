module

public import Proof.Sparse

@[expose] public section
/- The executable part has only integer coefficients. Each step is linked
to a polynomial operation in SparseProof.lean. -/
namespace Four
def axis (i : Fin 4) : Poly := single
  (![ (1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1) ] i) 1
def constP (x : ℤ) : Poly := single (0,0,0,0) x
def minus (a b : Poly) := addMul a (constP (-1)) b
def xyz (a b c d : Poly) := times (times (times a b) c) d
def oct (a b c d : Poly) :=
  let r := pow a 2
  let s := pow b 2
  let t := pow c 2
  let u := pow d 2
  let f := minus (minus (plus r s) t) u
  let g := minus (minus (pow f 2) (times (times (constP 4) r) s)) (times (times (constP 4) t) u)
  minus (pow g 2) (times (constP 64) (pow (xyz a b c d) 2))
def letters : Poly :=
  times (times (constP (-16)) (xyz (axis 0) (axis 1) (axis 2) (axis 3)))
    (oct (axis 0) (axis 1) (axis 2) (axis 3))
def diag : Poly := times (constP 2) (axis 0)
def negN : Poly := times (constP (-1))
  (plus (plus (plus (pow (axis 0) 2) (pow (axis 1) 2)) (pow (axis 2) 2)) (pow (axis 3) 2))
def iter : ℕ → Poly × Poly
  | 0 => (constP 2,diag)
  | n+1 =>
    let p := iter n
    (p.2, addMul (times p.1 negN) p.2 diag)
def factorials (k : Key) : ℕ :=
  k.1.factorial * k.2.1.factorial * k.2.2.1.factorial * k.2.2.2.factorial
def combine (p q : Poly) : ℤ :=
  (q.toList.map fun a => (factorials a.1 : ℤ) * get p a.1 * a.2).sum
def answer (q : ℕ) : ℤ := combine (iter (12*q)).1 (pow letters q)

end Four
