module

public import Proof.WGIcosahedralHalfTurnData
public import Proof.WGIcosahedralBlocks
public import Proof.WGSpinDirectionAverage

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The exact half-turn certificates interpreted on the simplex. -/

noncomputable section
namespace TP144.Qu.Icosahedral.HalfTurn
open MvPolynomial

private abbrev RealPoly := MvPolynomial (Fin 3) ℝ

private def exponent (k : Key) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![k.1,k.2.1,k.2.2]

private def embedReal : Coeff →+* ℝ := Zsqrtd.toReal (by decide)

private def embedComplex : Coeff →+* ℂ := Complex.ofRealHom.comp embedReal

private def atom (a : Entry) : RealPoly := monomial (exponent a.1) (embedReal a.2)

private def value (p : Poly) : RealPoly := (p.map atom).sum

private theorem value_insert (a : Entry) (p : Poly) : value (insertTerm a p) = value p + atom a := by
  induction p with
  | nil => simp [value,insertTerm]
  | cons b p ih =>
    by_cases h : a.1 = b.1
    · simp only [insertTerm,h,ite_true,value,List.map_cons,List.sum_cons,atom,map_add]
      abel
    · simp only [insertTerm,h,ite_false,value,List.map_cons,List.sum_cons] at *
      rw [ih,add_assoc]

private theorem value_plus (p q : Poly) : value (plus p q) = value p + value q := by
  induction q generalizing p with
  | nil => simp [plus,value]
  | cons a q ih =>
    change value (plus (insertTerm a p) q) = _
    rw [ih,value_insert]
    simp only [value,List.map_cons,List.sum_cons,add_assoc]

private theorem value_negate (q : Poly) :
    value (q.map fun a => (a.1,-a.2)) = -value q := by
  induction q with
  | nil => simp [value]
  | cons a q ih =>
    simp only [List.map_cons,value,List.sum_cons,neg_add_rev,atom,map_neg] at *
    rw [ih]
    abel

private theorem value_minus (p q : Poly) : value (minus p q) = value p - value q := by
  rw [minus,value_plus,value_negate,sub_eq_add_neg]

private theorem exponent_shift (a b : Entry) :
    exponent (shift a b).1 = exponent a.1 + exponent b.1 := by
  ext i
  fin_cases i <;> simp [exponent,shift]

private theorem value_shift (a : Entry) (p : Poly) : value (p.map (shift a)) = atom a * value p := by
  induction p with
  | nil => simp [value]
  | cons b p ih =>
    change atom (shift a b) + value (p.map (shift a)) = atom a * (atom b + value p)
    rw [ih,mul_add]
    simp only [atom,monomial_mul_monomial,exponent_shift,
      show (shift a b).2 = a.2*b.2 from rfl,map_mul]

private theorem value_times (p q : Poly) : value (times p q) = value p * value q := by
  have h (p r : Poly) :
      value (p.foldl (fun r a => plus r (q.map (shift a))) r) = value r + value p * value q := by
    induction p generalizing r with
    | nil => simp [value]
    | cons a p ih =>
      rw [List.foldl_cons,ih,value_plus,value_shift]
      change _ = value r + (atom a + value p) * value q
      rw [add_mul,add_assoc]
  simpa [times,value] using h p []

private theorem value_const (a : Coeff) : value (const a) = C (embedReal a) := by
  have he : exponent (0,0,0) = 0 := by ext i; fin_cases i <;> simp [exponent]
  simp [value,const,atom,he]

private theorem value_pow (p : Poly) (n : ℕ) : value (pow p n) = value p^n := by
  induction n with
  | zero => simp [pow,value_const]
  | succ n ih => rw [pow,value_times,ih,pow_succ]

private theorem value_axis :
    value xVar = X 0 ∧ value yVar = X 1 ∧ value zVar = X 2 := by
  have he₀ : exponent (1,0,0) = Finsupp.single 0 1 := by
    ext i; fin_cases i <;> simp [exponent]
  have he₁ : exponent (0,1,0) = Finsupp.single 1 1 := by
    ext i; fin_cases i <;> simp [exponent]
  have he₂ : exponent (0,0,1) = Finsupp.single 2 1 := by
    ext i; fin_cases i <;> simp [exponent]
  simp [value,atom,xVar,yVar,zVar,he₀,he₁,he₂,X]

private theorem embedReal_root : embedReal root = Real.sqrt 5 := by
  simp [root,embedReal,Zsqrtd.toReal_apply]

private theorem embed_nonneg (a : Coeff) (h : 0 ≤ lowerCoefficient a) : 0 ≤ embedReal a := by
  have h₁ : (2236/1000:ℝ) ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
  have h₂ : Real.sqrt 5 ≤ (2237/1000:ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hh : (0:ℝ) ≤ (lowerCoefficient a : ℝ) := by exact_mod_cast h
  have he (q : Coeff) : embedReal q = (q.re : ℝ)+(q.im : ℝ)*Real.sqrt 5 := by
    simp [embedReal,Zsqrtd.toReal_apply]
  rw [he]
  by_cases ha : 0 ≤ a.im
  · have hi : (0:ℝ) ≤ (a.im:ℝ) := by exact_mod_cast ha
    have hc := mul_le_mul_of_nonneg_left h₁ hi
    simp only [lowerCoefficient,ha,ite_true] at hh
    push_cast at hh
    linarith only [hc,hh]
  · have hi : a.im ≤ 0 := le_of_lt (lt_of_not_ge ha)
    have hi' : (a.im:ℝ) ≤ 0 := by exact_mod_cast hi
    have hc := mul_le_mul_of_nonpos_left h₂ hi'
    simp only [lowerCoefficient,ha,ite_false] at hh
    push_cast at hh
    linarith only [hc,hh]

private theorem value_nonneg (p : Poly) (hp : coefficientsNonnegative p = true)
    (v : Fin 3 → ℝ) (hv : ∀ i, 0 ≤ v i) : 0 ≤ eval v (value p) := by
  rw [value,map_list_sum]
  apply List.sum_nonneg
  rintro _ h
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  have he : 0 ≤ lowerCoefficient a.2 := of_decide_eq_true (List.all_eq_true.mp hp a ha)
  rw [atom,eval_monomial]
  exact mul_nonneg (embed_nonneg _ he)
    (Finset.prod_nonneg fun i _ => pow_nonneg (hv i) _)

def highWeightReal : ℝ := (3+Real.sqrt 5)/8
def lowWeightReal : ℝ := (3-Real.sqrt 5)/8

def halfSquare (x y z : ℝ) : ℝ :=
  x*y*z*(halfOrbit (1/4) highWeightReal lowWeightReal x y z)^2

theorem halfSquare_nonneg (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ halfSquare x y z := by unfold halfSquare; positivity

private def numerator (x y z : ℝ) : ℝ :=
  x*y*z*(halfOrbit 2 (3+Real.sqrt 5) (3-Real.sqrt 5) x y z)^2

private theorem eval_rawHalf (x y z : Poly) (v : Fin 3 → ℝ) :
    eval v (value (rawHalf x y z)) =
      numerator (eval v (value x)) (eval v (value y)) (eval v (value z)) := by
  simp only [rawHalf,rawDiscriminant,numerator,halfOrbit,discriminant,value_times,value_minus,
    value_plus,value_pow,value_const,map_add,map_sub,map_mul,map_pow,eval_C,map_ofNat,embedReal_root]

private theorem disc_scale {R : Type*} [CommRing R] (k a b c : R) :
    discriminant (k*a) (k*b) (k*c) = k^2 * discriminant a b c := by
  unfold discriminant
  ring

private theorem numerator_half (x y z : ℝ) :
    numerator x y z = (2:ℝ)^36 * halfSquare x y z := by
  have hc : halfOrbit (8*(1/4)) (8*highWeightReal) (8*lowWeightReal) x y z =
      (8:ℝ)^6 * halfOrbit (1/4) highWeightReal lowWeightReal x y z := by
    simp only [halfOrbit,mul_assoc,disc_scale]
    ring
  have h₁ : (8:ℝ)*(1/4) = 2 := by norm_num
  have h₂ : 8*highWeightReal = 3+Real.sqrt 5 := by unfold highWeightReal; ring
  have h₃ : 8*lowWeightReal = 3-Real.sqrt 5 := by unfold lowWeightReal; ring
  rw [h₁,h₂,h₃] at hc
  unfold numerator halfSquare
  rw [hc]
  ring

private theorem numerator_scale (k x y z : ℝ) :
    numerator (k*x) (k*y) (k*z) = k^15 * numerator x y z := by
  unfold numerator halfOrbit
  simp_rw [← mul_assoc 2 k, mul_comm 2 k, mul_assoc,← mul_assoc (3+Real.sqrt 5) k,
    mul_comm (3+Real.sqrt 5) k,mul_assoc,← mul_assoc (3-Real.sqrt 5) k,
    mul_comm (3-Real.sqrt 5) k,mul_assoc,disc_scale]
  ring

private theorem numerator_cycle (x y z : ℝ) : numerator y z x = numerator x y z := by
  unfold numerator halfOrbit
  ring

private theorem vector_nonneg {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ∀ i : Fin 3, 0 ≤ (![x,y,z] : Fin 3 → ℝ) i := by
  intro i
  fin_cases i <;> first | exact hx | exact hy | exact hz

private theorem corner_bound (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    numerator (2*a+b+c) b c ≤ 200000 * (a+b+c)^15 := by
  have h := value_nonneg _ corner_checked ![a,b,c] (vector_nonneg ha hb hc)
  simpa [cornerDifference,value_minus,value_times,value_const,value_pow,value_plus,eval_rawHalf,map_ofNat,
    value_axis,sub_nonneg] using h

private theorem center_bound (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    numerator (b+c) (c+a) (a+b) ≤ 200000 * (a+b+c)^15 := by
  have h := value_nonneg _ center_checked ![a,b,c] (vector_nonneg ha hb hc)
  simpa [centerDifference,value_minus,value_times,value_const,value_pow,value_plus,eval_rawHalf,map_ofNat,
    value_axis,sub_nonneg] using h

private theorem corner_simplex (x y z : ℝ) (hx : 1/2 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x+y+z = 1) : numerator x y z ≤ 200000/(2:ℝ)^15 := by
  have h := corner_bound (2*x-1) (2*y) (2*z) (by linarith) (by positivity) (by positivity)
  rw [show 2*(2*x-1)+2*y+2*z = 2*x by linarith,numerator_scale,
    show 2*x-1+2*y+2*z = 1 by linarith,one_pow] at h
  linarith

theorem halfSquare_bound (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x+y+z = 1) : halfSquare x y z ≤ 200000/(2:ℝ)^51 := by
  have hn : numerator x y z ≤ 200000/(2:ℝ)^15 := by
    by_cases hx' : 1/2 ≤ x
    · exact corner_simplex x y z hx' hy hz hs
    by_cases hy' : 1/2 ≤ y
    · rw [← numerator_cycle]; exact corner_simplex y z x hy' hz hx (by linarith)
    by_cases hz' : 1/2 ≤ z
    · rw [← numerator_cycle,← numerator_cycle]; exact corner_simplex z x y hz' hx hy (by linarith)
    have h := center_bound (1-2*x) (1-2*y) (1-2*z) (by linarith) (by linarith) (by linarith)
    rw [show 1-2*x+(1-2*y)+(1-2*z) = 1 by linarith,one_pow,
      show 1-2*y+(1-2*z) = 2*x by linarith,show 1-2*z+(1-2*x) = 2*y by linarith,
      show 1-2*x+(1-2*y) = 2*z by linarith,numerator_scale] at h
    linarith
  rw [numerator_half] at hn
  linarith

def halfPoly : SquarePoly := C ((1:ℂ)/2^36) * map Complex.ofRealHom (value rawPolynomial)

theorem halfPoly_eval (x y z : ℝ) :
    eval ![(x:ℂ),(y:ℂ),(z:ℂ)] halfPoly = (halfSquare x y z : ℂ) := by
  have hV : (Complex.ofRealHom ∘ ![x,y,z]) = ![(x:ℂ),(y:ℂ),(z:ℂ)] := by
    funext i; fin_cases i <;> rfl
  rw [halfPoly,eval_mul,eval_C,← hV,← map_eval]
  have hh : eval ![x,y,z] (value rawPolynomial) = (2:ℝ)^36 * halfSquare x y z := by
    simpa [rawPolynomial,eval_rawHalf,value_axis] using numerator_half x y z
  rw [hh]
  simp only [map_mul,map_pow,map_ofNat,Complex.ofRealHom_eq_coe]
  field_simp

private theorem entry_moment (a : Entry) (ha : a.1.1+a.1.2.1+a.1.2.2 = 15) :
    moment true (map Complex.ofRealHom (atom a)) =
      embedComplex (halfMomentTerm a) / (oddProduct 16 : ℂ) := by
  have hd : (exponent a.1).degree = 15 := by
    rw [Finsupp.degree_eq_sum,Fin.sum_univ_three]
    simpa [exponent] using ha
  rw [atom,map_monomial,moment_monomial,ite_eq_left rfl,hd]
  simp [momentWeight,Fin.prod_univ_three,exponent,halfMomentTerm,embedComplex]
  ring

theorem halfMoment : moment true halfPoly = (1/1203362940780 : ℂ) := by
  rw [halfPoly,C_mul',map_smul,smul_eq_mul,value,map_list_sum,map_list_sum,List.map_map,List.map_map]
  have h :
      rawPolynomial.map (fun a => moment true (map Complex.ofRealHom (atom a))) =
        rawPolynomial.map (fun a => embedComplex (halfMomentTerm a)/(oddProduct 16 : ℂ)) :=
    List.map_congr_left (fun a ha => entry_moment a (of_decide_eq_true (List.all_eq_true.mp
      rawPolynomial_degree_checked a ha)))
  change (1/2^36 : ℂ) * (rawPolynomial.map (fun a => moment true (map Complex.ofRealHom (atom a)))).sum = _
  rw [h]
  have hs (l : List Entry) :
      (l.map (fun a => embedComplex (halfMomentTerm a)/(oddProduct 16 : ℂ))).sum =
        embedComplex (l.map halfMomentTerm).sum/(oddProduct 16 : ℂ) := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih,add_div]
  rw [hs,halfMoment_checked,map_ofNat]
  norm_num [oddProduct,Nat.doubleFactorial]

end TP144.Qu.Icosahedral.HalfTurn

#print axioms TP144.Qu.Icosahedral.HalfTurn.halfSquare_bound
#print axioms TP144.Qu.Icosahedral.HalfTurn.halfMoment

