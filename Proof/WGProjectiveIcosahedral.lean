module

public import Proof.WGProjectiveSixty

@[expose] public section

/-! Identify the projective group of order sixty by its action on the Sylow two subgroups. -/

namespace TotalProduct.ProjectiveOrbits

open MulAction

variable {K : Type*} [Group K] [Fintype K]

private theorem two_sylow_card [Fact (Nat.Prime 2)] (hn : Nat.card K = 60)
    (P : Sylow 2 K) : Nat.card P = 4 := by
  rw [Sylow.card_eq_multiplicity, hn]
  decide +kernel

private theorem two_sylow_order [Fact (Nat.Prime 2)] (hn : Nat.card K = 60)
    (orders : ∀ g : K, orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 5)
    {P : Sylow 2 K} (g : P) (hg : g ≠ 1) : orderOf (g : K) = 2 := by
  have hd := orderOf_dvd_natCard g
  change orderOf g ∣ Nat.card (P : Subgroup K) at hd
  rw [two_sylow_card hn P, ← Subgroup.orderOf_coe (H := (P : Subgroup K)) g] at hd
  rcases orders g with h | h | h | h
  · exact (hg (Subtype.ext (orderOf_eq_one_iff.mp h))).elim
  · exact h
  · rw [h] at hd
    exact (by decide : ¬ 3 ∣ (4 : ℕ)) hd |>.elim
  · rw [h] at hd
    exact (by decide : ¬ 5 ∣ (4 : ℕ)) hd |>.elim

private theorem two_sylow_commute [Fact (Nat.Prime 2)] (hn : Nat.card K = 60)
    (orders : ∀ g : K, orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 5)
    (P : Sylow 2 K) (a b : P) : Commute a b := by
  classical
  have hi (g : P) : g⁻¹ = g := by
    by_cases hg : g = 1
    · simp [hg]
    · have ho := two_sylow_order hn orders g hg
      rw [Subgroup.orderOf_coe] at ho
      exact inv_eq_of_mul_eq_one_right (by simpa only [ho, pow_two] using pow_orderOf_eq_one g)
  exact (hi (a*b)).symm.trans (by rw [mul_inv_rev, hi b, hi a])

private theorem not_dvd_centralizer {g : K} {p q : ℕ} [Fact p.Prime]
    (hg : orderOf g = q) (hc : p.Coprime q)
    (hbad : ∀ a : K, orderOf a ≠ p*q) : ¬ p ∣ Nat.card (Subgroup.centralizer {g}) := by
  intro h
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' p h
  have ha' : orderOf (a : K) = p := (Subgroup.orderOf_coe a).trans ha
  have hh : Commute (a : K) g := Subgroup.mem_centralizer_singleton_iff.mp a.property
  exact hbad _ (by rw [hh.orderOf_mul_eq_mul_orderOf_of_coprime (by simpa [ha',hg] using hc),ha',hg])

private theorem centralizer_two_le (hn : Nat.card K = 60)
    (orders : ∀ g : K, orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 5)
    {g : K} (hg : orderOf g = 2) : Nat.card (Subgroup.centralizer {g}) ≤ 4 := by
  let C := Subgroup.centralizer {g}
  have hdiv : Nat.card C ∣ 60 := hn ▸ C.card_subgroup_dvd_card
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h₃ : ¬ 3 ∣ Nat.card C := not_dvd_centralizer hg (by decide) (fun a h => by
    have ha := orders a
    omega)
  have h₅ : ¬ 5 ∣ Nat.card C := not_dvd_centralizer hg (by decide) (fun a h => by
    have ha := orders a
    omega)
  have hcheck : ∀ i : Fin 61, i.val ∣ 60 → ¬ 3 ∣ i.val → ¬ 5 ∣ i.val → i.val ≤ 4 := by
    decide +kernel
  exact hcheck ⟨Nat.card C,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hdiv)⟩ hdiv h₃ h₅

private theorem sylow_eq_centralizer_involution [Fact (Nat.Prime 2)] (hn : Nat.card K = 60)
    (orders : ∀ g : K, orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 5)
    (P : Sylow 2 K) {g : K} (hg : orderOf g = 2) (hm : g ∈ P) :
    (P : Subgroup K) = Subgroup.centralizer {g} := by
  refine Subgroup.eq_of_le_of_card_ge ?_ ((centralizer_two_le hn orders hg).trans_eq (two_sylow_card hn P).symm)
  intro a ha
  exact Subgroup.mem_centralizer_singleton_iff.mpr
    (congrArg Subtype.val (two_sylow_commute hn orders P ⟨a,ha⟩ ⟨g,hm⟩).eq)

omit [Fintype K] in
private theorem involution_mem_sylow {g : K} (h : orderOf g = 2) : ∃ P : Sylow 2 K, g ∈ P := by
  have hp : IsPGroup 2 (Subgroup.zpowers g) :=
    IsPGroup.of_card (n := 1) (by simpa only [Nat.card_zpowers, pow_one] using h)
  obtain ⟨P,hP⟩ := hp.exists_le_sylow
  exact ⟨P,hP (Subgroup.mem_zpowers g)⟩

private theorem centralizer_three_card [Fact (Nat.Prime 2)] (hn : Nat.card K = 60)
    (orders : ∀ g : K, orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 5)
    {g : K} (hg : orderOf g = 3) : Nat.card (Subgroup.centralizer {g}) = 3 := by
  let C := Subgroup.centralizer {g}
  have hdiv : Nat.card C ∣ 60 := hn ▸ C.card_subgroup_dvd_card
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h₂ : ¬ 2 ∣ Nat.card C := not_dvd_centralizer hg (by decide) (fun a h => by
    have ha := orders a
    omega)
  have h₅ : ¬ 5 ∣ Nat.card C := not_dvd_centralizer hg (by decide) (fun a h => by
    have ha := orders a
    omega)
  let a : C := ⟨g,Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
  have ha : 3 ∣ Nat.card C := by
    have hh := orderOf_dvd_natCard a
    rwa [← Subgroup.orderOf_coe, hg] at hh
  have hcheck : ∀ i : Fin 61, i.val ∣ 60 → ¬ 2 ∣ i.val → ¬ 5 ∣ i.val → 3 ∣ i.val → i.val = 3 := by
    decide +kernel
  exact hcheck ⟨Nat.card C,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hdiv)⟩ hdiv h₂ h₅ ha

omit [Fintype K] in
private theorem conjugacy_card_mul_centralizer_card (g : K) :
    Nat.card (orbit (ConjAct K) g) * Nat.card (Subgroup.centralizer {g}) = Nat.card K := by
  have h := Nat.card_congr (orbitProdStabilizerEquivGroup (ConjAct K) g)
  rw [Nat.card_prod, ConjAct.stabilizer_eq_centralizer] at h
  exact h

private theorem involution_card [Fact (Nat.Prime 2)] (hn : Nat.card K = 60)
    (orders : ∀ g : K, orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 5)
    (conjugate : ∀ g h : K, orderOf g = 2 → orderOf h = 2 → IsConj g h) :
    Nat.card {g : K // orderOf g = 2} = 15 := by
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' (G := K) 2 (hn ▸ (by decide : 2 ∣ (60 : ℕ)))
  obtain ⟨P,hP⟩ := involution_mem_sylow ha
  have h := conjugacy_card_mul_centralizer_card a
  rw [← sylow_eq_centralizer_involution hn orders P ha hP, two_sylow_card hn P, hn] at h
  have heq : {g : K | orderOf g = 2} = orbit (ConjAct K) a := by
    ext g
    rw [Set.mem_ofPred_eq, ConjAct.mem_orbit_conjAct]
    constructor
    · exact fun hg => conjugate g a hg ha
    · intro hga
      obtain ⟨k,hk⟩ := isConj_iff.mp hga.symm
      have hh := (MulAut.conj k).orderOf_eq a
      change orderOf (k*a*k⁻¹) = orderOf a at hh
      rwa [hk,ha] at hh
  change Nat.card {g : K | orderOf g = 2} = 15
  rw [heq]
  omega

private theorem two_sylow_count [Fact (Nat.Prime 2)] (hn : Nat.card K = 60)
    (orders : ∀ g : K, orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 5)
    (conjugate : ∀ g h : K, orderOf g = 2 → orderOf h = 2 → IsConj g h) :
    Nat.card (Sylow 2 K) = 5 := by
  classical
  let S := Sylow 2 K
  let : Fintype S := Fintype.ofFinite S
  let f : (Σ P : S, {g : P // g ≠ 1}) → {g : K // orderOf g = 2} :=
    fun ⟨_,g,hg⟩ => ⟨g, two_sylow_order hn orders g hg⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨P,a,ha⟩ ⟨Q,b,hb⟩ hab
      have hval : (a : K) = (b : K) := congrArg Subtype.val hab
      have ho := two_sylow_order hn orders a ha
      have hP := sylow_eq_centralizer_involution hn orders P ho a.property
      have hQ := sylow_eq_centralizer_involution hn orders Q ho (hval ▸ b.property)
      have hpq : P = Q := Sylow.ext (hP.trans hQ.symm)
      subst Q
      have hab' : a = b := Subtype.ext hval
      subst b
      rfl
    · rintro ⟨g,hg⟩
      obtain ⟨P,hP⟩ := involution_mem_sylow hg
      refine ⟨⟨P,⟨g,hP⟩,fun h => ?_⟩,rfl⟩
      have hh : g = 1 := congrArg Subtype.val h
      simp [hh] at hg
  have h := Nat.card_congr (Equiv.ofBijective f hbij)
  have h3 (P : S) : Nat.card {g : P // g ≠ 1} = 3 := by
    let : Fintype P := Fintype.ofFinite P
    let : Unique {g : P // g = 1} := ⟨⟨⟨1,rfl⟩⟩,fun x => Subtype.ext x.property⟩
    have h1 : Fintype.card {g : P // g = 1} = 1 := Fintype.card_unique
    have h4 : Fintype.card P = 4 := Nat.card_eq_fintype_card.symm.trans (two_sylow_card hn P)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (· = (1 : P)), h1]
    change Fintype.card (P : Subgroup K) - 1 = 3
    rw [h4]
  have hsum : Nat.card S * 3 = 15 := by
    calc
      Nat.card S * 3 = ∑ _ : S, (3 : ℕ) := by
        rw [Nat.card_eq_fintype_card,Finset.sum_const,Finset.card_univ]
        rfl
      _ = Nat.card (Σ P : S, {g : P // g ≠ 1}) := by rw [Nat.card_sigma]; simp only [h3]
      _ = _ := h.trans (involution_card hn orders conjugate)
  change Nat.card S = 5
  omega

/-- A group of order sixty with the indicated element orders and one involution class is \(A_5\). -/
theorem alternating_of_sixty_orders (hn : Nat.card K = 60)
    (orders : ∀ g : K, orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 5)
    (conjugate : ∀ g h : K, orderOf g = 2 → orderOf h = 2 → IsConj g h) :
    Nonempty (K ≃* alternatingGroup (Fin 5)) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S := Sylow 2 K
  let : Fintype S := Fintype.ofFinite S
  have hS := two_sylow_count hn orders conjugate
  let φ := MulAction.toPermHom K S
  let P : S := Classical.choice (inferInstance : Nonempty S)
  have hStab : Nat.card (stabilizer K P) = 12 := by
    have h := Nat.card_congr (orbitProdStabilizerEquivGroup K P)
    rw [Nat.card_prod, orbit_eq_univ, Nat.card_coe_set_eq, Set.ncard_univ, hS, hn] at h
    omega
  have hker_le : φ.ker ≤ stabilizer K P := by
    intro g hg
    exact DFunLike.congr_fun (MonoidHom.mem_ker.mp hg) P
  have hdiv : Nat.card φ.ker ∣ 12 := hStab ▸ Subgroup.card_dvd_of_le hker_le
  have hkle : Nat.card φ.ker ≤ 12 := Nat.le_of_dvd (by decide) hdiv
  have orbit_le (g : K) (hg : g ∈ φ.ker) : Nat.card (orbit (ConjAct K) g) ≤ Nat.card φ.ker := by
    refine Nat.card_le_card_of_injective (fun a => (⟨a,?_⟩ : φ.ker)) ?_
    · obtain ⟨k,hk⟩ := isConj_iff.mp (ConjAct.mem_orbit_conjAct.mp a.property).symm
      rw [← hk]
      exact (show φ.ker.Normal from inferInstance).conj_mem g hg k
    · intro a b hab
      exact Subtype.ext (congrArg (fun q : φ.ker => (q : K)) hab)
  have hbot : φ.ker = ⊥ := by
    apply le_antisymm _ bot_le
    intro g hg
    change g = 1
    rcases orders g with h | h | h | h
    · exact orderOf_eq_one_iff.mp h
    · obtain ⟨R,hR⟩ := involution_mem_sylow h
      have hh := conjugacy_card_mul_centralizer_card g
      rw [← sylow_eq_centralizer_involution hn orders R h hR, two_sylow_card hn R, hn] at hh
      have hle := orbit_le g hg
      omega
    · have hh := conjugacy_card_mul_centralizer_card g
      rw [centralizer_three_card hn orders h, hn] at hh
      have hle := orbit_le g hg
      omega
    · have hd := orderOf_dvd_natCard (⟨g,hg⟩ : φ.ker)
      rw [← Subgroup.orderOf_coe, h] at hd
      exact ((by decide : ¬ 5 ∣ (12 : ℕ)) (hd.trans hdiv)).elim
  let e : S ≃ Fin 5 := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans hS)
  let ψ := e.permCongrHom.toMonoidHom.comp φ
  have hψ : Function.Injective ψ :=
    e.permCongrHom.injective.comp ((MonoidHom.ker_eq_bot_iff φ).mp hbot)
  let U : K ≃* ψ.range := MulEquiv.ofBijective ψ.rangeRestrict
    ⟨fun _ _ h => hψ (congrArg Subtype.val h),ψ.rangeRestrict_surjective⟩
  have hr := Nat.card_congr U.toEquiv
  rw [hn] at hr
  have hi := ψ.range.index_mul_card
  rw [← hr, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin,
    show (5 : ℕ).factorial = 120 by decide] at hi
  have he := Equiv.Perm.eq_alternatingGroup_of_index_eq_two (show ψ.range.index = 2 by omega)
  exact he ▸ ⟨U⟩

end TotalProduct.ProjectiveOrbits

namespace TotalProduct
open scoped LinearAlgebra.Projectivization

variable {G : Type*} [Group G] [Fintype G]

theorem Irrep.alternating_of_projective_sixty (Y : Irrep G) (hd : Y.d = 2)
    (hn : Nat.card (G ⧸ Y.scalarSubgroup) = 60)
    (hD : ∀ m : ℕ, 3 ≤ m → ¬ Nonempty ((G ⧸ Y.scalarSubgroup) ≃* DihedralGroup m)) :
    Nonempty ((G ⧸ Y.scalarSubgroup) ≃* alternatingGroup (Fin 5)) := by
  let K := G ⧸ Y.scalarSubgroup
  let : Fintype K := Fintype.ofFinite _
  let : MulAction K (ℙ ℂ Y.V) := Y.projectiveLineAction
  have h60 : Fintype.card K = 60 := Nat.card_eq_fintype_card.symm.trans hn
  rcases ProjectiveOrbits.order_or_short_orbit_with_orders
    (Y.projective_fixed_points_two hd) (by rw [h60]; decide) with ⟨x,hx⟩ | ⟨_,_,h⟩
  · have h₁ := Y.projective_orbit_gt_one hd x
    obtain ⟨m,hm,he⟩ := Y.dihedral_of_projective_two_orbit hd x (by omega)
    exact (hD m (by omega) he).elim
  · exact ProjectiveOrbits.alternating_of_sixty_orders hn (h h60).1 (h h60).2

variable [DecidableEq G]

theorem estimates_of_projective_alternating_five_bound
    (remaining : ∀ Y : Irrep G, Y.d = 2 →
      Nonempty ((G ⧸ Y.scalarSubgroup) ≃* alternatingGroup (Fin 5)) →
      load Y ≤ 1710/1000) : Estimates G :=
  estimates_of_projective_sixty_bound
    (fun Y hd hn hD => remaining Y hd (Y.alternating_of_projective_sixty hd hn hD))

theorem global_of_projective_alternating_five_bound
    (remaining : ∀ Y : Irrep G, Y.d = 2 →
      Nonempty ((G ⧸ Y.scalarSubgroup) ≃* alternatingGroup (Fin 5)) →
      load Y ≤ 2005/1000) :
    (3 : ℝ) ^ (3 * Fintype.card G) * D G ^ 8 ≤ Cstar ^ 8 ∧
    (score G = Cstar ↔ ∃ c t : Bool, Nonempty (G ≃* TP144.W c t)) ∧
    (Fintype.card G ≠ 144 → score G < 2021551/1000000) :=
  global_of_projective_sixty_bound
    (fun Y hd hn hD => remaining Y hd (Y.alternating_of_projective_sixty hd hn hD))

end TotalProduct

#print axioms TotalProduct.ProjectiveOrbits.alternating_of_sixty_orders
#print axioms TotalProduct.Irrep.alternating_of_projective_sixty
#print axioms TotalProduct.estimates_of_projective_alternating_five_bound
#print axioms TotalProduct.global_of_projective_alternating_five_bound
