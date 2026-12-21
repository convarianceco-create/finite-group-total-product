module

public import Proof.WGThreeOrder18

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Every group of order thirty has an abelian normal subgroup of index two. -/

noncomputable section
open Finset

namespace TotalProduct.Irrep

variable {G : Type*} [Group G] [Fintype G]

private abbrev SylowLetters (G : Type*) [Group G] (p : ℕ) :=
  Σ P : Sylow p G, {g : (P : Subgroup G) // g ≠ 1}

private def sylowLetter {p : ℕ} (v : SylowLetters G p) : G := v.2.val.val

omit [Fintype G] in
private theorem sylowLetter_order {p : ℕ} [Fact p.Prime] (hc : ∀ P : Sylow p G, Nat.card P = p)
    (v : SylowLetters G p) : orderOf (sylowLetter v) = p := by
  rcases v with ⟨P,g,hg⟩
  have hdiv := orderOf_dvd_natCard g
  change orderOf g ∣ Nat.card P at hdiv
  rw [hc P] at hdiv
  have ho : orderOf g = p := ((Nat.dvd_prime (Fact.out : p.Prime)).mp hdiv).resolve_left
    (fun he => hg (orderOf_eq_one_iff.mp he))
  exact (orderOf_injective P.1.subtype Subtype.val_injective g).trans ho

private theorem sylowLetter_injective {p : ℕ} [Fact p.Prime]
    (hc : ∀ P : Sylow p G, Nat.card P = p) : Function.Injective (sylowLetter (G := G) (p := p)) := by
  rintro ⟨P,x,hx⟩ ⟨Q,y,hy⟩ h
  have h' : (x : G) = (y : G) := h
  have hxord : orderOf (x : G) = p := sylowLetter_order hc ⟨P,x,hx⟩
  have hzord : Nat.card (Subgroup.zpowers (x : G)) = p := (Nat.card_zpowers _).trans hxord
  have hP : Subgroup.zpowers (x : G) = P.1 := Subgroup.eq_of_le_of_card_ge
    (Subgroup.zpowers_le.mpr x.property) (by rw [hzord, hc P])
  have hQ : Subgroup.zpowers (x : G) = Q.1 := Subgroup.eq_of_le_of_card_ge
    (Subgroup.zpowers_le.mpr (h'.symm ▸ y.property)) (by rw [hzord, hc Q])
  have he : P = Q := Sylow.ext (hP.symm.trans hQ)
  subst Q
  exact congrArg (Sigma.mk P) (Subtype.ext (Subtype.ext h'))

private theorem card_sylowLetters {p : ℕ} (hc : ∀ P : Sylow p G, Nat.card P = p) :
    Nat.card (SylowLetters G p) = Nat.card (Sylow p G) * (p-1) := by
  classical
  let : Fintype (Sylow p G) := Fintype.ofFinite _
  let (P : Sylow p G) : Fintype (P : Subgroup G) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.card_eq_fintype_card]
  have h (P : Sylow p G) : Fintype.card {g : (P : Subgroup G) // g ≠ 1} = p-1 := by
    have hp (inst : Fintype (P : Subgroup G)) : @Fintype.card (P : Subgroup G) inst = p :=
      (@Nat.card_eq_fintype_card (P : Subgroup G) inst).symm.trans (hc P)
    rw [Fintype.card_subtype_compl, hp]
    simp
  simp only [h, sum_const, card_univ, smul_eq_mul]

private theorem normal_sylow_orders30 (hn : Nat.card G = 30) :
    Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 5 G) = 1 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h₃ (P : Sylow 3 G) : Nat.card P = 3 := by rw [P.card_eq_multiplicity, hn]; decide +kernel
  have h₅ (P : Sylow 5 G) : Nat.card P = 5 := by rw [P.card_eq_multiplicity, hn]; decide +kernel
  have hdiv {p : ℕ} [Fact p.Prime] (k : ℕ) (hP : ∀ P : Sylow p G, Nat.card P = p)
      (hp : 0 < p) (hk : k*p = 30) : Nat.card (Sylow p G) ∣ k := by
    let P : Sylow p G := Classical.choice inferInstance
    have hi := P.1.index_mul_card
    change P.index * Nat.card P = Nat.card G at hi
    rw [hP, hn, ← hk] at hi
    have hh := P.card_dvd_index
    rwa [Nat.eq_of_mul_eq_mul_right hp hi] at hh
  have d₃ := hdiv 10 h₃ (by decide) (by decide)
  have d₅ := hdiv 6 h₅ (by decide) (by decide)
  have hm₃ := card_sylow_modEq_one 3 G
  have hm₅ := card_sylow_modEq_one 5 G
  have ha : Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 10 :=
    (show ∀ n : Fin 11, n.val ∣ 10 → n.val ≡ 1 [MOD 3] → n.val = 1 ∨ n.val = 10 by decide)
      ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 10) d₃)⟩ d₃ hm₃
  have hb : Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 6 :=
    (show ∀ n : Fin 7, n.val ∣ 6 → n.val ≡ 1 [MOD 5] → n.val = 1 ∨ n.val = 6 by decide)
      ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 6) d₅)⟩ d₅ hm₅
  rcases ha with ha | ha
  · exact Or.inl ha
  rcases hb with hb | hb
  · exact Or.inr hb
  exfalso
  have hj : Function.Injective (Sum.elim (sylowLetter (G := G) (p := 3)) (sylowLetter (G := G) (p := 5))) := by
    intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (sylowLetter_injective h₃ hab)
      | inr b =>
        have he := congrArg orderOf hab
        change orderOf (sylowLetter a) = orderOf (sylowLetter b) at he
        rw [sylowLetter_order h₃, sylowLetter_order h₅] at he
        omega
    | inr a =>
      cases b with
      | inl b =>
        have he := congrArg orderOf hab
        change orderOf (sylowLetter a) = orderOf (sylowLetter b) at he
        rw [sylowLetter_order h₅, sylowLetter_order h₃] at he
        omega
      | inr b => exact congrArg Sum.inr (sylowLetter_injective h₅ hab)
  have hh := Nat.card_le_card_of_injective _ hj
  rw [Nat.card_sum, card_sylowLetters h₃, card_sylowLetters h₅, ha, hb, hn] at hh
  omega

private theorem commutative_card15 {K : Type*} [Group K] [Finite K] (hK : Nat.card K = 15) :
    IsMulCommutative K := by
  classical
  let : Fintype K := Fintype.ofFinite K
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let Q : Sylow 5 K := Classical.choice inferInstance
  have hQ : Nat.card Q = 5 := by rw [Q.card_eq_multiplicity, hK]; decide +kernel
  have hi : Q.index = 3 := by
    have he := Q.1.index_mul_card
    change Q.index * Nat.card Q = Nat.card K at he
    rw [hQ,hK] at he
    omega
  have hz := sylow_le_center Q (by decide) hQ hi (by rw [hK]; decide)
  let := Subgroup.normal_of_le_center hz
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : IsCyclic (K ⧸ Q.1) := isCyclic_of_prime_card (show Nat.card (K ⧸ Q.1) = 3 from hi)
  exact (QuotientGroup.mk' Q.1).isMulCommutative_of_isCyclic_of_ker_le_center
    ((QuotientGroup.ker_mk' Q.1).symm ▸ hz)

theorem degree_le_two_order30 (Y : Irrep G) (hn : Fintype.card G = 30) : Y.d ≤ 2 := by
  classical
  have hG : Nat.card G = 30 := Nat.card_eq_fintype_card.trans hn
  have hcase {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hq : 2 < q)
      (ha : 2*q*p = 30) (hc : Nat.card (Sylow p G) = 1)
      (hP : ∀ P : Sylow p G, Nat.card P = p) (hqt : q = 3 ∨ q = 5) : Y.d ≤ 2 := by
    have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp hc).1
    let P : Sylow p G := Classical.choice inferInstance
    let := P.normal_of_subsingleton
    let K := G ⧸ P.1
    have hp : 0 < p := (Fact.out : p.Prime).pos
    have hk : Nat.card K = 2*q := by
      have h := P.1.index_mul_card
      change Nat.card K * Nat.card P = Nat.card G at h
      rw [hP,hG,← ha] at h
      exact Nat.eq_of_mul_eq_mul_right hp h
    let Q : Sylow q K := Classical.choice inferInstance
    have hqcard : Nat.card Q = q := by
      rw [Q.card_eq_multiplicity, hk]
      rcases hqt with rfl | rfl <;> decide +kernel
    have hidx : Q.index = 2 := by
      have h := Q.1.index_mul_card
      change Q.index * Nat.card Q = Nat.card K at h
      rw [hqcard, hk] at h
      exact Nat.eq_of_mul_eq_mul_right (Fact.out : q.Prime).pos h
    have hd := Q.card_dvd_index
    rw [hidx] at hd
    have hUniq : Nat.card (Sylow q K) = 1 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp hd with hh | hh
      · exact hh
      · have he := card_sylow_modEq_one q K
        rw [hh] at he
        change 2 % q = 1 % q at he
        rw [Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt (by omega : 1 < q)] at he
        omega
    have : Subsingleton (Sylow q K) := (Nat.card_eq_one_iff_unique.mp hUniq).1
    let := Q.normal_of_subsingleton
    let H := Q.1.comap (QuotientGroup.mk' P.1)
    have hH : H.index = 2 := (Q.1.index_comap_of_surjective (QuotientGroup.mk'_surjective P.1)).trans hidx
    have hHcard : Nat.card H = 15 := by
      have h := H.index_mul_card
      rw [hH,hG] at h
      omega
    have : IsMulCommutative H := commutative_card15 hHcard
    simpa only [hH] using Y.degree_le_index_of_abelian H
  rcases normal_sylow_orders30 hG with h3 | h5
  · let : Fact (Nat.Prime 3) := ⟨by decide⟩
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact hcase (p := 3) (q := 5) (by decide) (by decide) h3
      (fun P => by rw [P.card_eq_multiplicity, hG]; decide +kernel) (by decide)
  · let : Fact (Nat.Prime 3) := ⟨by decide⟩
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact hcase (p := 5) (q := 3) (by decide) (by decide) h5
      (fun P => by rw [P.card_eq_multiplicity, hG]; decide +kernel) (by decide)

end TotalProduct.Irrep

#print axioms TotalProduct.Irrep.degree_le_two_order30
