module

public import Proof.WGProjectiveOrders
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The action on the four Sylow three subgroups identifies the order-twenty-four case. -/
noncomputable section
namespace TotalProduct.ProjectiveOrbits
open MulAction
open scoped Pointwise

variable {K V : Type*} [Group K] [Fintype K] [MulAction K V]

omit [Fintype K] in
private theorem short_orbit_of_stable_pair (F : Set V) (hF : F.ncard = 2)
    (hstable : ∀ (g : K) {v : V}, v ∈ F → g • v ∈ F) : ∃ x : V, Nat.card (orbit K x) ≤ 2 := by
  have hpos : 0 < F.ncard := by omega
  have hfin := Set.finite_of_ncard_pos hpos
  obtain ⟨x,hx⟩ := (Set.ncard_pos hfin).mp hpos
  refine ⟨x,?_⟩
  rw [Nat.card_coe_set_eq, ← hF]
  exact Set.ncard_le_ncard (by rintro y ⟨g,rfl⟩; exact hstable g hx) hfin

omit [Fintype K] in
private theorem square_on_stable_pair {F : Set V} (hF : F.ncard = 2)
    (g : K) (hstable : ∀ {v : V}, v ∈ F → g • v ∈ F) {x : V} (hx : x ∈ F) : (g*g) • x = x := by
  obtain ⟨a,b,hab,h⟩ := Set.ncard_eq_two.mp hF
  have ha : g • a = a ∨ g • a = b := by
    have h' := hstable (show a ∈ F by simp [h])
    simpa [h] using h'
  have hb : g • b = a ∨ g • b = b := by
    have h' := hstable (show b ∈ F by simp [h])
    simpa [h] using h'
  have hn : g • a ≠ g • b := fun he => hab (by
    have hh := congrArg (g⁻¹ • ·) he
    simpa only [inv_smul_smul] using hh)
  have hxy : x=a ∨ x=b := by simpa [h] using hx
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (hn (ha.trans hb.symm)).elim
  · rcases hxy with rfl | rfl
    · rw [mul_smul,ha,ha]
    · rw [mul_smul,hb,hb]
  · rcases hxy with rfl | rfl
    · rw [mul_smul,ha,hb]
    · rw [mul_smul,hb,ha]
  · exact (hn (ha.trans hb.symm)).elim

variable [Fact (Nat.Prime 3)]

private def sylowPoints (P : Sylow 3 K) : Set V := {x | ∀ g : P, (g : K) • x = x}

omit [Fintype K] [Fact (Nat.Prime 3)] in
private theorem sylowPoints_map (g : K) (P : Sylow 3 K) {x : V} (hx : x ∈ sylowPoints P) :
    g • x ∈ sylowPoints (g • P) := by
  intro a
  have ha := a.property
  change (a : K) ∈ ((g • P : Sylow 3 K) : Subgroup K) at ha
  rw [Sylow.coe_subgroup_smul] at ha
  change (a : K) ∈ (P : Subgroup K).map (MulAut.conj g).toMonoidHom at ha
  rw [Subgroup.mem_map_equiv,MulAut.conj_symm_apply] at ha
  have he := hx ⟨g⁻¹*a*g,ha⟩
  change (a : K) • (g • x) = g • x
  calc
    _ = g • ((g⁻¹*(a : K)*g) • x) := by simp [← mul_smul,mul_assoc]
    _ = _ := congrArg (g • ·) he

private theorem three_sylow_card (hn : Nat.card K = 24) (P : Sylow 3 K) : Nat.card P = 3 := by
  rw [P.card_eq_multiplicity,hn]
  have h : Nat.factorization 24 3 = 1 := by decide +kernel
  rw [h,pow_one]

private theorem sylowPoints_card (hn : Nat.card K = 24)
    (hfix : ∀ g : K, g ≠ 1 → Nat.card (fixedBy V g) = 2) (P : Sylow 3 K) :
    (sylowPoints P : Set V).ncard = 2 := by
  let : IsCyclic P := isCyclic_of_prime_card (three_sylow_card hn P)
  obtain ⟨a,ha⟩ := exists_zpow_surjective P
  have ha' : (a : K) ≠ 1 := by
    intro he
    have he' : a = 1 := Subtype.ext he
    have h : Subsingleton P := ⟨fun x y => by
      obtain ⟨i,rfl⟩ := ha x
      obtain ⟨j,rfl⟩ := ha y
      simp [he']⟩
    have hf := Nat.card_of_subsingleton (1 : P)
    change Nat.card (P : Subgroup K) = 1 at hf
    rw [three_sylow_card hn P] at hf
    omega
  have he : (sylowPoints P : Set V) = fixedBy V (a : K) := by
    ext x
    constructor
    · intro hx
      exact hx a
    · intro hx b
      obtain ⟨i,rfl⟩ := ha b
      exact (stabilizer K x).zpow_mem (show (a : K) ∈ stabilizer K x from hx) i
  rw [he,← Nat.card_coe_set_eq,hfix _ ha']

omit [Fintype K] [Fact (Nat.Prime 3)] in
private theorem no_central_nonidentity (hfix : ∀ g : K, g ≠ 1 → Nat.card (fixedBy V g) = 2)
    (hshort : ∀ x : V, 2 < Nat.card (orbit K x)) (c : K) (hc : c ≠ 1)
    (hcomm : ∀ g : K, Commute c g) : False := by
  have hF : (fixedBy V c).ncard = 2 := hfix c hc
  obtain ⟨x,hx⟩ := short_orbit_of_stable_pair (K := K) (fixedBy V c) hF (fun g {v} hv => by
    change c • (g • v) = g • v
    change c • v = v at hv
    rw [← mul_smul,(hcomm g).eq,mul_smul,hv])
  exact (not_le_of_gt (hshort x)) hx

theorem symmetric_of_order_twenty_four (hn : Nat.card K = 24)
    (hfix : ∀ g : K, g ≠ 1 → Nat.card (fixedBy V g) = 2)
    (hshort : ∀ x : V, 2 < Nat.card (orbit K x)) : Nonempty (K ≃* Equiv.Perm (Fin 4)) := by
  classical
  let S := Sylow 3 K
  let : Fintype S := Fintype.ofFinite _
  obtain ⟨P⟩ := Sylow.nonempty (p := 3) (G := K)
  have hindex : (P : Subgroup K).index = 8 := by
    have h := (P : Subgroup K).index_mul_card
    rw [three_sylow_card hn P,hn] at h
    omega
  have hdvd : Nat.card S ∣ 8 := hindex ▸ Sylow.card_dvd_index P
  have hmod : Nat.card S % 3 = 1 := card_sylow_modEq_one 3 K
  have hle : Nat.card S ≤ 8 := Nat.le_of_dvd (by decide) hdvd
  have hchoices : ∀ j : Fin 9, j.val ∣ 8 → j.val % 3 = 1 → j.val = 1 ∨ j.val = 4 := by decide +kernel
  have hS : Nat.card S = 4 := (hchoices ⟨Nat.card S,by omega⟩ hdvd hmod).resolve_left (fun h => by
    have : Subsingleton S := Finite.card_le_one_iff_subsingleton.mp h.le
    have hP := sylowPoints_card hn hfix P
    obtain ⟨x,hx⟩ := short_orbit_of_stable_pair (K := K) (sylowPoints P) hP (fun g {v} hv => by
      have hh := sylowPoints_map g P hv
      rwa [Subsingleton.elim (g • P) P] at hh)
    exact (not_le_of_gt (hshort x)) hx)
  let φ := MulAction.toPermHom K S
  have hker_mem (g : φ.ker) (R : S) : (g : K) • R = R :=
    DFunLike.congr_fun (MonoidHom.mem_ker.mp g.property) R
  have hker_sq (g : φ.ker) : (g : K)*(g : K) = 1 := by
    by_contra hne
    have hP := sylowPoints_card hn hfix P
    obtain ⟨x,hx⟩ := (Set.ncard_pos (Set.finite_of_ncard_pos (by omega : 0 < (sylowPoints P : Set V).ncard))).mp
      (by omega : 0 < (sylowPoints P : Set V).ncard)
    have hf : orbit K x ⊆ fixedBy V ((g : K)*(g : K)) := by
      rintro y ⟨k,rfl⟩
      apply square_on_stable_pair (sylowPoints_card hn hfix (k • P)) g.val
      · intro z hz
        have hz' := sylowPoints_map g.val (k • P) hz
        rwa [hker_mem g (k • P)] at hz'
      · exact sylowPoints_map k P hx
    have hF : (fixedBy V ((g : K)*(g : K))).ncard = 2 := hfix _ hne
    have hl := Set.ncard_le_ncard hf (Set.finite_of_ncard_pos (by omega : 0 < (fixedBy V ((g : K)*(g : K))).ncard))
    have hs : 2 < (orbit K x).ncard := hshort x
    omega
  have hStab : Nat.card (stabilizer K P) = 6 := by
    have h := Nat.card_congr (orbitProdStabilizerEquivGroup K P)
    rw [Nat.card_prod, orbit_eq_univ, Nat.card_coe_set_eq, Set.ncard_univ, hS, hn] at h
    omega
  have hkdiv : Nat.card φ.ker ∣ 6 := hStab ▸ Subgroup.card_dvd_of_le
    (show φ.ker ≤ stabilizer K P from fun g hg => hker_mem ⟨g,hg⟩ P)
  have hthree : ¬3 ∣ Nat.card φ.ker := by
    intro hd
    obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' (G := φ.ker) 3 hd
    have h : g^2 = 1 := by
      rw [pow_two]
      apply Subtype.ext
      change ((g : K)*(g : K)) = 1
      exact hker_sq g
    have hh := orderOf_dvd_iff_pow_eq_one.mpr h
    rw [hg] at hh
    exact (by decide : ¬ 3 ∣ (2 : ℕ)) hh
  have hsmall : ∀ j : Fin 7, j.val ∣ 6 → ¬3 ∣ j.val → j.val = 1 ∨ j.val = 2 := by decide +kernel
  have hker : Nat.card φ.ker = 1 := (hsmall ⟨Nat.card φ.ker, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hkdiv)⟩
    hkdiv hthree).resolve_right (fun hh => by
      obtain ⟨a,b,hab,he⟩ := Set.ncard_eq_two.mp (show (φ.ker : Set K).ncard = 2 from hh)
      have he' : (1 : K) = a ∨ (1 : K) = b := by
        have hm : (1 : K) ∈ (φ.ker : Set K) := φ.ker.one_mem
        rw [he] at hm
        simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hm
      obtain ⟨c,hc,hc'⟩ : ∃ c : K, c ≠ 1 ∧ (φ.ker : Set K) = {1,c} := by
        rcases he' with rfl | rfl
        · exact ⟨b,hab.symm,he⟩
        · exact ⟨a,hab,he.trans (Set.pair_comm _ _)⟩
      apply no_central_nonidentity hfix hshort c hc
      intro g
      have hC : c ∈ φ.ker := by change c ∈ (φ.ker : Set K); simp [hc']
      have hD := (show φ.ker.Normal from inferInstance).conj_mem c hC g
      have hD' : g*c*g⁻¹ = 1 ∨ g*c*g⁻¹ = c := by
        change g*c*g⁻¹ ∈ (φ.ker : Set K) at hD
        simpa [hc'] using hD
      rcases hD' with he | he
      · exact (hc (by have h := congrArg (fun t => g⁻¹*t*g) he; simpa [mul_assoc] using h)).elim
      · exact (show g*c = c*g from by
          have h := congrArg (· * g) he
          simpa [mul_assoc] using h).symm)
  have hφ : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp ((Subgroup.eq_bot_iff_card _).mpr hker)
  let e : S ≃ Fin 4 := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans hS)
  let ψ := e.permCongrHom.toMonoidHom.comp φ
  have hψ : Function.Injective ψ := e.permCongrHom.injective.comp hφ
  have hcard : Nat.card ψ.range = Nat.card (Equiv.Perm (Fin 4)) := by
    let U : K ≃* ψ.range := MulEquiv.ofBijective ψ.rangeRestrict
      ⟨fun _ _ h => hψ (congrArg Subtype.val h),ψ.rangeRestrict_surjective⟩
    rw [← Nat.card_congr U.toEquiv,hn,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
    decide
  exact ⟨MulEquiv.ofBijective ψ ⟨hψ,MonoidHom.range_eq_top.mp (Subgroup.eq_top_of_card_eq ψ.range hcard)⟩⟩

end TotalProduct.ProjectiveOrbits

#print axioms TotalProduct.ProjectiveOrbits.symmetric_of_order_twenty_four

