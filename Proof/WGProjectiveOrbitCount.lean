module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Set.Card

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Counting the exceptional orbits of a finite group whose nonidentity elements
each fix exactly two points. -/
noncomputable section
namespace TotalProduct.ProjectiveOrbits
open MulAction Finset

variable {K V : Type*} [Group K] [Fintype K] [MulAction K V]

private def exceptionalPoints (K V : Type*) [Group K] [MulAction K V] : SubMulAction K V where
  carrier := {x | ∃ g : K, g ≠ 1 ∧ g • x = x}
  smul_mem' h := by
    rintro x ⟨g,hg,hfix⟩
    refine ⟨h*g*h⁻¹, fun he => hg ?_, ?_⟩
    · have hh := congrArg (fun u => h⁻¹*u*h) he
      simpa [mul_assoc] using hh
    · simp [mul_smul, hfix]

private theorem exceptional_finite (hfix : ∀ g : K, g ≠ 1 → Nat.card (fixedBy V g) = 2) :
    Finite (exceptionalPoints K V) := by
  have hf (g : {g : K // g ≠ 1}) : Finite (fixedBy V g.val) :=
    Nat.finite_of_card_ne_zero (by rw [hfix _ g.property]; decide)
  let : ∀ g : {g : K // g ≠ 1}, Finite (fixedBy V g.val) := hf
  let f : (Σ g : {g : K // g ≠ 1}, fixedBy V g.val) → exceptionalPoints K V :=
    fun ⟨g,x⟩ => ⟨x.val,g.val,g.property,x.property⟩
  exact Finite.of_surjective f (by rintro ⟨x,g,hg,hx⟩; exact ⟨⟨⟨g,hg⟩,⟨x,hx⟩⟩,rfl⟩)

private def exceptionalFixedEquiv {g : K} (hg : g ≠ 1) :
    fixedBy (exceptionalPoints K V) g ≃ fixedBy V g where
  toFun x := ⟨x.val.val, congrArg Subtype.val x.property⟩
  invFun x := ⟨⟨x.val,g,hg,x.property⟩,Subtype.ext x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def exceptionalOrbitEquiv (x : exceptionalPoints K V) :
    orbit K x ≃ orbit K (x : V) where
  toFun y := ⟨y.val.val, by obtain ⟨g,h⟩ := y.property; exact ⟨g, congrArg Subtype.val h⟩⟩
  invFun y :=
    ⟨⟨y.val, by obtain ⟨g,h⟩ := y.property; exact h ▸ (g • x).property⟩,
      by obtain ⟨g,h⟩ := y.property; exact ⟨g, Subtype.ext h⟩⟩
  left_inv y := rfl
  right_inv y := rfl

/-- If no orbit has at most two points, the group has order twelve, twenty-four or sixty,
and an exceptional point has a stabilizer of order three. -/
theorem order_or_short_orbit_with_orders (hfix : ∀ g : K, g ≠ 1 → Nat.card (fixedBy V g) = 2)
    (hN : 4 ≤ Fintype.card K) :
    (∃ x : V, Nat.card (orbit K x) ≤ 2) ∨
      ((Fintype.card K = 12 ∨ Fintype.card K = 24 ∨ Fintype.card K = 60) ∧
        (∃ x : V, Nat.card (orbit K x) = Fintype.card K / 3) ∧
        (Fintype.card K = 60 →
          (∀ g : K, orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 5) ∧
          (∀ g h : K, orderOf g = 2 → orderOf h = 2 → IsConj g h))) := by
  classical
  by_cases hshort : ∃ x : V, Nat.card (orbit K x) ≤ 2
  · exact Or.inl hshort
  right
  let P := exceptionalPoints K V
  let : Finite P := exceptional_finite hfix
  let : Fintype P := Fintype.ofFinite P
  let O := Quotient (orbitRel K P)
  let : Fintype O := Fintype.ofFinite O
  let : ∀ g : K, Fintype (fixedBy P g) := fun g => Fintype.ofFinite _
  let : ∀ x : P, Fintype (orbit K x) := fun x => Fintype.ofFinite _
  let : ∀ x : P, Fintype (stabilizer K x) := fun x => Fintype.ofFinite _
  let n := Fintype.card K
  let s (a : O) := Fintype.card (orbit K (Quotient.out a))
  let t (a : O) := Fintype.card (stabilizer K (Quotient.out a))
  have hsize (a : O) : s a * t a = n := card_orbit_mul_card_stabilizer_eq_card_group _ _
  have hs (a : O) : 3 ≤ s a := by
    have h := Nat.card_congr (exceptionalOrbitEquiv (Quotient.out a))
    change Nat.card (orbit K (Quotient.out a)) = _ at h
    rw [Nat.card_eq_fintype_card] at h
    have hh : ¬ Nat.card (orbit K ((Quotient.out a : P) : V)) ≤ 2 := fun ha => hshort ⟨_,ha⟩
    change s a = _ at h
    omega
  have ht (a : O) : 2 ≤ t a := by
    obtain ⟨g,hg,hgx⟩ := (Quotient.out a : P).property
    have hge : Fintype.card (stabilizer K (Quotient.out a : P)) > 1 := by
      apply Fintype.one_lt_card_iff_nontrivial.mpr
      exact nontrivial_of_ne (⟨g, Subtype.ext hgx⟩ : stabilizer K (Quotient.out a : P)) 1
        (fun he => hg (congrArg Subtype.val he))
    exact hge
  have hP : Fintype.card P = ∑ a : O, s a := by
    rw [Fintype.card_congr (selfEquivSigmaOrbits K P), Fintype.card_sigma]
  have hBurn : (∑ a : O, s a) + 2*(n-1) = Fintype.card O * n := by
    have hB := sum_card_fixedBy_eq_card_orbits_mul_card_group K P
    have hterm (g : K) (hg : g ∈ (univ : Finset K).erase 1) : Fintype.card (fixedBy P g) = 2 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_congr (exceptionalFixedEquiv (mem_erase.mp hg).1),
        hfix _ (mem_erase.mp hg).1]
    have h1 : Fintype.card (fixedBy P (1 : K)) = Fintype.card P := by
      apply Fintype.card_congr
      exact ⟨Subtype.val, fun x => ⟨x,one_smul _ _⟩,fun _ => rfl,fun _ => rfl⟩
    have hsum := sum_erase_add (s := (univ : Finset K)) (fun g : K => Fintype.card (fixedBy P g)) (mem_univ (1 : K))
    rw [sum_congr rfl hterm, sum_const, card_erase_of_mem (mem_univ _), card_univ, h1, hP, hB,
      nsmul_eq_mul] at hsum
    change (n-1)*2 + (∑ a : O, s a) = Fintype.card O * n at hsum
    omega
  have hp : 4 ≤ n := hN
  have hu : 2*(∑ a : O, s a) ≤ Fintype.card O * n := by
    calc
      _ = ∑ a : O, 2*s a := mul_sum _ _ _
      _ ≤ ∑ _ : O, n := sum_le_sum fun a _ => by rw [← hsize a, mul_comm 2]; exact Nat.mul_le_mul_left _ (ht a)
      _ = _ := by simp
  have hO : Fintype.card O = 3 := by
    have hUpper : Fintype.card O ≤ 3 := by
      by_contra! h
      have h' := Nat.mul_le_mul_right n h
      omega
    have hLower : ¬Fintype.card O ≤ 1 := by
      intro h
      have h' := Nat.mul_le_mul_right n h
      omega
    have hl : Fintype.card O*3 ≤ ∑ a : O, s a := by
      calc
        _ = ∑ _ : O, 3 := by simp
        _ ≤ _ := sum_le_sum fun a _ => hs a
    by_contra hn
    have htwo : Fintype.card O = 2 := by omega
    rw [htwo] at hBurn hl
    omega
  have hreduced : (∑ a : O, s a) = n+2 := by rw [hO] at hBurn; omega
  obtain ⟨a,ha⟩ : ∃ a : O, t a = 2 := by
    by_contra! hh
    have hl : 3*(∑ a : O, s a) ≤ Fintype.card O * n := by
      calc
        _ = ∑ a : O, 3*s a := mul_sum _ _ _
        _ ≤ ∑ _ : O, n := by
          refine sum_le_sum fun a _ => ?_
          rw [← hsize a, mul_comm 3]
          exact Nat.mul_le_mul_left _ (by have := ht a; have := hh a; omega)
        _ = _ := by simp
    rw [hO,hreduced] at hl
    omega
  have hAs : s a * 2 = n := ha ▸ hsize a
  let S := (univ : Finset O).erase a
  have hS : S.card = 2 := by simp [S,hO]
  have hsumS : (∑ x ∈ S, s x) + s a = n+2 := (sum_erase_add (s := univ) s (mem_univ a)).trans hreduced
  obtain ⟨b,hb,hb₃⟩ : ∃ b ∈ S, t b ≤ 3 := by
    by_contra! hh
    have hl : 4*(∑ x ∈ S, s x) ≤ 2*n := by
      calc
        _ = ∑ b ∈ S, 4*s b := mul_sum _ _ _
        _ ≤ ∑ _ ∈ S, n := by
          refine sum_le_sum fun b hb => ?_
          rw [← hsize b, mul_comm 4]
          exact Nat.mul_le_mul_left _ (by have := hh b hb; omega)
        _ = _ := by simp [hS,two_mul]
    omega
  have hC : (S.erase b).card = 1 := by rw [card_erase_of_mem hb, hS]
  obtain ⟨c,hc⟩ := card_eq_one.mp hC
  have hsumC := sum_erase_add (s := S) s hb
  rw [hc,sum_singleton] at hsumC
  rw [← hsumC] at hsumS
  have hbs : t b = 3 := by
    have hB := hsize b
    have htB := ht b
    have hsC := hs c
    by_contra h
    have ht' : t b = 2 := by omega
    rw [ht'] at hB
    omega
  have hcs : 3 ≤ t c ∧ t c ≤ 5 := by
    have htC := ht c
    have hB := hsize b
    rw [hbs] at hB
    constructor
    · by_contra! h
      have hc' : t c = 2 := by omega
      have hCs := hsize c
      rw [hc'] at hCs
      have hsB := hs b
      omega
    · by_contra! h
      have hCs : s c * 6 ≤ n := (Nat.mul_le_mul_left _ h).trans (hsize c).le
      omega
  have hB := hsize b
  have hC := hsize c
  rw [hbs] at hB
  have htOpts : t c = 3 ∨ t c = 4 ∨ t c = 5 := by omega
  refine ⟨?_,⟨((Quotient.out b : P) : V), ?_⟩,?_⟩
  · rcases htOpts with hh | hh | hh <;> rw [hh] at hC <;> omega
  · rw [← Nat.card_congr (exceptionalOrbitEquiv (Quotient.out b)), Nat.card_eq_fintype_card]
    change s b = n/3
    omega
  · intro h60
    have hn60 : n = 60 := h60
    have hc₅ : t c = 5 := by
      rcases htOpts with hh | hh | hh
      · rw [hh] at hC
        omega
      · rw [hh] at hC
        omega
      · exact hh
    have stab_card (x : P) : t (Quotient.mk'' x) = Nat.card (stabilizer K x) := by
      let u : O := Quotient.mk'' x
      have ho : orbitRel K P (Quotient.out u) x := Quotient.exact (Quotient.out_eq' u)
      exact Nat.card_eq_fintype_card.symm.trans
        (Nat.card_congr (stabilizerEquivStabilizerOfOrbitRel ho).toEquiv)
    have choose_fixed (g : K) (hg : g ≠ 1) : ∃ x : P, g ∈ stabilizer K x := by
      let F := fixedBy V g
      have hF : Nat.card F = 2 := hfix g hg
      let : Finite F := Nat.finite_of_card_ne_zero (by rw [hF]; decide)
      let : Nontrivial F := Finite.one_lt_card_iff_nontrivial.mp (by rw [hF]; decide)
      let v : F := Classical.choice inferInstance
      exact ⟨⟨v.val,g,hg,v.property⟩,Subtype.ext v.property⟩
    have order_dvd_stab (g : K) (x : P) (hg : g ∈ stabilizer K x) :
        orderOf g ∣ t (Quotient.mk'' x) := by
      rw [stab_card]
      apply orderOf_dvd_iff_pow_eq_one.mpr
      let k : stabilizer K x := ⟨g,hg⟩
      exact congrArg Subtype.val (pow_card_eq_one' (x := k))
    have htCases (u : O) : t u = 2 ∨ t u = 3 ∨ t u = 5 := by
      by_cases hUa : u = a
      · exact Or.inl (hUa.symm ▸ ha)
      · by_cases hUb : u = b
        · exact Or.inr (Or.inl (hUb.symm ▸ hbs))
        · have hu' : u ∈ S.erase b := by simp [S,hUa,hUb]
          rw [hc,mem_singleton] at hu'
          exact Or.inr (Or.inr (hu'.symm ▸ hc₅))
    constructor
    · intro g
      by_cases hg : g = 1
      · simp [hg]
      obtain ⟨x,hx⟩ := choose_fixed g hg
      have hd := order_dvd_stab g x hx
      have hd₀ : orderOf g ≠ 1 := fun he => hg (orderOf_eq_one_iff.mp he)
      rcases htCases (Quotient.mk'' x) with hu | hu | hu
      · rw [hu] at hd
        exact Or.inr (Or.inl (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hd₀))
      · rw [hu] at hd
        exact Or.inr (Or.inr (Or.inl (((Nat.dvd_prime Nat.prime_three).mp hd).resolve_left hd₀)))
      · rw [hu] at hd
        exact Or.inr (Or.inr (Or.inr (((Nat.dvd_prime Nat.prime_five).mp hd).resolve_left hd₀)))
    · intro g k hg hk
      have hg₀ : g ≠ 1 := fun h => by rw [h,orderOf_one] at hg; omega
      have hk₀ : k ≠ 1 := fun h => by rw [h,orderOf_one] at hk; omega
      obtain ⟨x,hx⟩ := choose_fixed g hg₀
      obtain ⟨y,hy⟩ := choose_fixed k hk₀
      have hall (l : K) (hl : orderOf l = 2) (v : P) (hv : l ∈ stabilizer K v) :
          (Quotient.mk'' v : O) = a := by
        by_contra he
        have ht' : t (Quotient.mk'' v) = 3 ∨ t (Quotient.mk'' v) = 5 := by
          by_cases hb' : (Quotient.mk'' v : O) = b
          · exact Or.inl (hb'.symm ▸ hbs)
          · have hm : (Quotient.mk'' v : O) ∈ S.erase b := by simp [S,he,hb']
            rw [hc,mem_singleton] at hm
            exact Or.inr (hm.symm ▸ hc₅)
        have hd := order_dvd_stab l v hv
        rw [hl] at hd
        rcases ht' with ht' | ht' <;> rw [ht'] at hd <;> omega
      have hxy := (hall k hk y hy).trans (hall g hg x hx).symm
      obtain ⟨b,hb⟩ : y ∈ orbit K x := Quotient.exact hxy
      change b • x = y at hb
      have hmem : b*g*b⁻¹ ∈ stabilizer K y := by
        change (b*g*b⁻¹) • y = y
        change g • x = x at hx
        rw [← hb]
        simp [mul_smul,hx]
      have hc₂ : Nat.card (stabilizer K y) = 2 := by rw [← stab_card,hall k hk y hy,ha]
      obtain ⟨u,v,huv,he⟩ := Set.ncard_eq_two.mp
        (show (stabilizer K y : Set K).ncard = 2 from hc₂)
      have h1mem : (1 : K) ∈ (stabilizer K y : Set K) := (stabilizer K y).one_mem
      have h1 : (1 : K) = u ∨ (1 : K) = v := by
        rw [he] at h1mem
        simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using h1mem
      have hg' : b*g*b⁻¹ ≠ 1 := fun he => hg₀ (by
        have hh := congrArg (fun a => b⁻¹*a*b) he
        simpa [mul_assoc] using hh)
      have hsame (j : K) (hj : j ≠ 1) (hm : j ∈ stabilizer K y) : j = if 1 = u then v else u := by
        have hJ : j ∈ (stabilizer K y : Set K) := hm
        rw [he] at hJ
        have hJ' : j = u ∨ j = v := by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hJ
        rcases h1 with h1 | h1
        · rw [ite_eq_left h1]
          exact hJ'.resolve_left fun e => hj (e.trans h1.symm)
        · have hN : ¬(1 : K) = u := fun h => huv (h.symm.trans h1)
          rw [ite_eq_right hN]
          exact hJ'.resolve_right fun e => hj (e.trans h1.symm)
      exact isConj_iff.mpr ⟨b,(hsame _ hg' hmem).trans (hsame k hk₀ hy).symm⟩

theorem order_or_short_orbit (hfix : ∀ g : K, g ≠ 1 → Nat.card (fixedBy V g) = 2)
    (hN : 4 ≤ Fintype.card K) :
    (∃ x : V, Nat.card (orbit K x) ≤ 2) ∨
      ((Fintype.card K = 12 ∨ Fintype.card K = 24 ∨ Fintype.card K = 60) ∧
        ∃ x : V, Nat.card (orbit K x) = Fintype.card K / 3) :=
  (order_or_short_orbit_with_orders hfix hN).imp id (fun h => ⟨h.1,h.2.1⟩)

end TotalProduct.ProjectiveOrbits

#print axioms TotalProduct.ProjectiveOrbits.order_or_short_orbit
#print axioms TotalProduct.ProjectiveOrbits.order_or_short_orbit_with_orders

