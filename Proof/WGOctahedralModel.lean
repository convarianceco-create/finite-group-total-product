module

public import Proof.WGOctahedralLetters
public import Proof.WGProjectiveOctahedral
public import Proof.WGKleinBasis

@[expose] public section

/-! A normal Klein four group determines a Pauli frame and, at projective order
twenty-four, uniform fibers in the octahedral alphabet. -/
noncomputable section
namespace TP144.Qu.Octahedral
open TotalProduct Matrix Finset TensorTest

variable {G : Type*} [Group G] [Fintype G]

private theorem normalize_involution (Y : Irrep G) (a : G)
    (ha : QuotientGroup.mk' Y.scalarSubgroup a ^ 2 = 1) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ (u • Y.ρ a) * (u • Y.ρ a) = -1 := by
  have he : QuotientGroup.mk' Y.scalarSubgroup (a*a) = QuotientGroup.mk' Y.scalarSubgroup 1 := by
    rw [map_mul,map_one,← pow_two,ha]
  obtain ⟨z,hz,h⟩ := (Y.projective_eq_iff_unit_smul (a*a) 1).mp he
  have hz₀ : z ≠ 0 := fun h => by simp [h] at hz
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq ((-1 : ℂ)/z) zero_lt_two
  have hun : ‖u‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg u) (by decide : (2:ℕ) ≠ 0)).mp
    rw [← norm_pow,hu,norm_div,hz,norm_neg,norm_one,div_one]
  refine ⟨u,hun,?_⟩
  rw [smul_mul_smul_comm,← map_mul,h,map_one,smul_smul,← pow_two,hu,
    div_mul_cancel₀ _ hz₀,neg_one_smul]

private theorem pauli_square (i : Fin 3) : pauli i * pauli i = -1 := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [pauli,pauliQuad,spin,mul_apply,Fin.sum_univ_two]

private theorem norm_eq_one_of_det (Y : Irrep G) (B : Module.Basis (Fin 2) ℂ Y.V) (g : G) :
    ‖(LinearMap.toMatrix B B (Y.ρ g)).det‖ = 1 := by
  let D := Matrix.detMonoidHom.comp ((LinearMap.toMatrixAlgEquiv B).toMonoidHom.comp Y.ρ)
  have h : (D g)^Fintype.card G = 1 := by rw [← map_pow,pow_card_eq_one,map_one]
  exact Complex.norm_eq_one_of_pow_eq_one h Fintype.card_ne_zero

private theorem klein_letters {A : Type*} [Group A] [IsKleinFour A] :
    ∃ a b : A, a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b ∧ a*b ≠ 1 ∧
      Function.Injective (![a,b,a*b] : Fin 3 → A) ∧
      ∀ g : A, g ≠ 1 → ∃ j : Fin 3, (![a,b,a*b] : Fin 3 → A) j = g := by
  classical
  let : Finite A := Nat.finite_of_card_ne_zero (IsKleinFour.card_four (G := A) ▸ by decide)
  let : Fintype A := Fintype.ofFinite _
  have hA : Fintype.card A = 4 := Nat.card_eq_fintype_card.symm.trans IsKleinFour.card_four
  let e₀ : Fin 4 ≃ A := (Fintype.equivFinOfCardEq hA).symm
  let e := e₀.trans (Equiv.swap (e₀ 0) 1)
  have he : e 0 = 1 := by simp [e]
  let a := e 1
  let b := e 2
  have ha : a ≠ 1 := fun h => (by decide : (1 : Fin 4) ≠ 0) (e.injective (h.trans he.symm))
  have hb : b ≠ 1 := fun h => (by decide : (2 : Fin 4) ≠ 0) (e.injective (h.trans he.symm))
  have hab : a ≠ b := fun h => (by decide : (1 : Fin 4) ≠ 2) (e.injective h)
  have hab₀ : a*b ≠ 1 := fun h => hab (by rw [← inv_eq_of_mul_eq_one_right h, inv_eq_of_mul_eq_one_right (IsKleinFour.mul_self a)])
  have hab₁ : a*b ≠ a := fun h => hb (mul_left_cancel (h.trans (mul_one _).symm))
  have hab₂ : a*b ≠ b := fun h => ha (mul_right_cancel (h.trans (one_mul _).symm))
  refine ⟨a,b,ha,hb,hab,hab₀,?_,?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (hab h).elim
      | exact (hab h.symm).elim
      | exact (hab₁ h).elim
      | exact (hab₁ h.symm).elim
      | exact (hab₂ h).elim
      | exact (hab₂ h.symm).elim
  · intro g hg
    have hset : ({1,a,b,a*b} : Finset A) = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      simp [ha,hb,hab,hab₀,hab₁,hab₂,Ne.symm]
    have hm : g ∈ ({1,a,b,a*b} : Finset A) := hset.symm ▸ mem_univ g
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with h | h | h | h
    · exact (hg h).elim
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩

set_option maxHeartbeats 1100000 in
theorem alphabet_of_normal_klein (Y : Irrep G) (hd : Y.d = 2)
    (hn : Nat.card (G ⧸ Y.scalarSubgroup) = 24)
    (H : Subgroup (G ⧸ Y.scalarSubgroup)) [H.Normal] [IsKleinFour H] :
    ∃ (B : Module.Basis (Fin 2) ℂ Y.V) (q : ℕ) (f : G → Fin 24) (z : G → ℂ),
      0 < q ∧ Even q ∧ (∀ g, ‖z g‖ = 1) ∧
      (∀ g, LinearMap.toMatrix B B (Y.ρ g) = z g • letter (f g)) ∧
      ∀ j : Fin 24, Fintype.card {g // f g = j} = q := by
  classical
  let P := G ⧸ Y.scalarSubgroup
  let p := QuotientGroup.mk' Y.scalarSubgroup
  let : Fintype P := Fintype.ofFinite _
  let : Fintype Y.scalarSubgroup := Fintype.ofFinite _
  have hp : Function.Surjective p := QuotientGroup.mk'_surjective _
  obtain ⟨a,b,ha,hb,hab,hab₀,hi,hex⟩ := klein_letters (A := H)
  obtain ⟨x,hx⟩ := hp a.val
  obtain ⟨y,hy⟩ := hp b.val
  let l : Fin 3 → G := ![x,y,x*y]
  let h : Fin 3 → H := ![a,b,a*b]
  have hl (i : Fin 3) : p (l i) = (h i : P) := by
    fin_cases i
    · exact hx
    · exact hy
    · change p (x*y) = a.val*b.val; rw [map_mul,hx,hy]
  have hne (i : Fin 3) : p (l i) ≠ 1 := by
    rw [hl]
    intro hh
    have he : h i = 1 := Subtype.ext hh
    fin_cases i
    · exact ha he
    · exact hb he
    · exact hab₀ he
  have hsq (i : Fin 3) : p (l i)^2 = 1 := by rw [hl,pow_two]; exact congrArg Subtype.val (IsKleinFour.mul_self (h i))
  have hχ (i : Fin 3) : Y.χ (l i) = 0 := trace_zero_of_projective_sq Y hd (l i) (hne i) (hsq i)
  obtain ⟨u,hu,hU⟩ := normalize_involution Y x (hsq 0)
  obtain ⟨v,hv,hV⟩ := normalize_involution Y y (hsq 1)
  have hu₀ : u ≠ 0 := fun h => by simp [h] at hu
  have hv₀ : v ≠ 0 := fun h => by simp [h] at hv
  have hanti : (u • Y.ρ x)*(v • Y.ρ y) = -((v • Y.ρ y)*(u • Y.ρ x)) := by
    have he := trace_formula Y hd x y
    have h₀ : Y.χ x = 0 := hχ 0
    have h₁ : Y.χ y = 0 := hχ 1
    have h₂ : Y.χ (x*y) = 0 := hχ 2
    simp only [h₀,h₁,h₂,zero_mul,sub_zero,zero_smul,add_zero] at he
    rw [smul_mul_smul_comm,smul_mul_smul_comm,mul_comm v u,eq_neg_of_add_eq_zero_left he,smul_neg]
  obtain ⟨B,hB₀,hB₁,hB₂⟩ := Klein.quaternion_basis hd _ _ hU hV hanti
  let F := LinearMap.toMatrixAlgEquiv B
  let M := F.toMonoidHom.comp Y.ρ
  let d : Fin 3 → ℂ := ![u,v,u*v]
  have hd₀ (i : Fin 3) : d i ≠ 0 := by
    fin_cases i
    · exact hu₀
    · exact hv₀
    · exact mul_ne_zero hu₀ hv₀
  have hframe (i : Fin 3) : d i • M (l i) = pauli i := by
    fin_cases i
    · change u • F (Y.ρ x) = pauli 0
      rw [← map_smul]
      exact hB₀
    · change v • F (Y.ρ y) = pauli 1
      rw [← map_smul]
      exact hB₁
    · change (u*v) • F (Y.ρ (x*y)) = pauli 2
      rw [← map_smul, map_mul Y.ρ, ← smul_mul_smul_comm]
      exact hB₂
  have heq (g : G) (i : Fin 3) : ∃ j : Fin 3, p (g*l i*g⁻¹) = p (l j) := by
    have hmem : p (g*l i*g⁻¹) ∈ H := by
      rw [map_mul,map_mul,map_inv,hl]
      exact (inferInstance : H.Normal).conj_mem _ (h i).property _
    have hnon : p (g*l i*g⁻¹) ≠ 1 := by
      rw [map_mul,map_mul,map_inv]
      intro h'
      exact hne i (by simpa [mul_assoc] using congrArg (fun t => (p g)⁻¹*t*p g) h')
    obtain ⟨j,hj⟩ := hex ⟨_,hmem⟩ (fun h' => hnon (congrArg Subtype.val h'))
    exact ⟨j,(congrArg Subtype.val hj).symm.trans (hl j).symm⟩
  have hf (g : G) (i j : Fin 3) (he : p (g*l i*g⁻¹) = p (l j)) :
      ∃ b : Bool, M g*pauli i = signedPauli (j,b)*M g := by
    obtain ⟨c,hc⟩ := (Y.projective_eq_iff_smul _ _).mp he
    have hM : M (g*l i*g⁻¹) = c • M (l j) := by
      change F (Y.ρ (g*l i*g⁻¹)) = c • F (Y.ρ (l j))
      rw [hc,map_smul]
    let k := (d i*c)/(d j)
    have hc' : M g*pauli i*M g⁻¹ = k • pauli j := by
      rw [← hframe i,← hframe j,mul_smul_comm,smul_mul_assoc,← map_mul,← map_mul,hM,smul_smul,
        smul_smul,show k*d j = d i*c from div_mul_cancel₀ _ (hd₀ j)]
    have hL : M g⁻¹ * M g = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
    have hR : M g * M g⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
    have hs : (M g*pauli i*M g⁻¹)*(M g*pauli i*M g⁻¹) = -1 := by
      calc
        _ = M g*(pauli i*(M g⁻¹*M g)*pauli i)*M g⁻¹ := by noncomm_ring
        _ = _ := by rw [hL,mul_one,pauli_square,mul_neg,mul_one,neg_mul,hR]
    rw [hc',smul_mul_smul_comm,pauli_square,smul_neg,neg_inj] at hs
    have hk : k*k = 1 :=
      smul_left_injective ℂ (one_ne_zero : (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0)
        (hs.trans (one_smul ℂ _).symm)
    have hm' : M g*pauli i = (k • pauli j)*M g := by
      simpa only [mul_assoc,hL,mul_one] using congrArg (· * M g) hc'
    rcases mul_self_eq_one_iff.mp hk with h | h
    · exact ⟨false,by simpa only [signedPauli_false,h,one_smul] using hm'⟩
    · exact ⟨true,by simpa only [signedPauli_true,h,neg_one_smul] using hm'⟩
  have hmodel (g : G) : ∃ j : Fin 24, ∃ z : ℂ, ‖z‖ = 1 ∧ M g = z • letter j := by
    obtain ⟨i,hi₀⟩ := heq g 0
    obtain ⟨j,hj₀⟩ := heq g 1
    have hij : i ≠ j := by
      intro he
      rw [← he,← hi₀] at hj₀
      simp only [map_mul,map_inv] at hj₀
      have eq : p (l 1) = p (l 0) := by
        simpa [mul_assoc] using congrArg (fun t : P => (p g)⁻¹*t*p g) hj₀
      rw [hl,hl] at eq
      exact (by decide : (1 : Fin 3) ≠ 0) (hi (Subtype.ext eq))
    obtain ⟨ε,hε⟩ := hf g 0 i hi₀
    obtain ⟨δ,hδ⟩ := hf g 1 j hj₀
    let A : AxisPair := ⟨((i,ε),(j,δ)),hij⟩
    exact ⟨indexOf A, phase_of_intertwines (M g) (norm_eq_one_of_det Y B g) A hε hδ⟩
  choose f z hz hf' using hmodel
  have hsame {g t : G} (h : f g = f t) : p g = p t := by
    have ht : z t ≠ 0 := fun h' => by have hh := hz t; simp [h'] at hh
    apply (Y.projective_eq_iff_smul g t).mpr
    refine ⟨z g / z t,F.injective ?_⟩
    change M g = F _
    rw [map_smul,show F (Y.ρ t) = M t from rfl,hf' g,hf' t,h,smul_smul,div_mul_cancel₀ _ ht]
  let s := Function.surjInv hp
  have hs (a : P) : p (s a) = a := Function.rightInverse_surjInv hp a
  let C : P → Fin 24 := f ∘ s
  have hC : Function.Injective C := fun a b he => by
    have hh := hsame he
    simpa only [hs a,hs b] using hh
  have hCard : Fintype.card P = Fintype.card (Fin 24) := by
    rw [← Nat.card_eq_fintype_card,hn,Fintype.card_fin]
  let E := Equiv.ofBijective C ((Fintype.bijective_iff_injective_and_card C).mpr ⟨hC,hCard⟩)
  have hE (g : G) : E (p g) = f g := by
    obtain ⟨a,ha⟩ := E.surjective (f g)
    have hh : p (s a) = p g := hsame ha
    rw [hs a] at hh
    exact hh ▸ ha
  have hEven : Even (Fintype.card Y.scalarSubgroup) := by
    let k := x*y*x⁻¹*y⁻¹
    have hzero (i : Fin 3) : adj Y.χ (l i) = 0 := by rw [adj,hχ,zero_mul]
    have hneg : Y.ρ k = -1 := comm_negative Y hd x y (hzero 0) (hzero 1) (hzero 2)
    let c : Y.scalarSubgroup := ⟨k,(Y.mem_scalarSubgroup_iff k).mpr ⟨-1,by rw [hneg,neg_one_smul]⟩⟩
    have hpow : (-1 : Module.End ℂ Y.V)^(Fintype.card Y.scalarSubgroup) = 1 := by
      rw [← hneg,← map_pow]
      have hc : k^(Fintype.card Y.scalarSubgroup) = 1 :=
        congrArg Subtype.val (pow_card_eq_one (x := c))
      rw [hc,map_one]
    rcases Nat.even_or_odd (Fintype.card Y.scalarSubgroup) with he | ho
    · exact he
    · rw [ho.neg_pow,one_pow] at hpow
      have hh := smul_left_injective ℂ (one_ne_zero : (1 : Module.End ℂ Y.V) ≠ 0)
        (show (-1 : ℂ) • (1 : Module.End ℂ Y.V) = (1 : ℂ) • 1 by simpa using hpow)
      norm_num at hh
  refine ⟨B,Fintype.card Y.scalarSubgroup,f,z,Fintype.card_pos,hEven,hz,hf',fun j => ?_⟩
  have hF (g : G) : f g = j ↔ p g = E.symm j := by
    rw [← hE]
    exact E.eq_symm_apply.symm
  exact Fintype.card_congr ((Equiv.subtypeEquivRight hF).trans
    ((MonoidHom.fiberEquivKerOfSurjective hp _).trans (Equiv.subtypeEquivRight fun g => by rw [QuotientGroup.ker_mk'])))

omit [Fintype G] in
theorem normal_klein_of_projective_symmetric (Y : Irrep G)
    (e : (G ⧸ Y.scalarSubgroup) ≃* Equiv.Perm (Fin 4)) :
    ∃ H : Subgroup (G ⧸ Y.scalarSubgroup), H.Normal ∧ IsKleinFour H := by
  let A := alternatingGroup (Fin 4)
  let C := commutator A
  have h₄ : Nat.card (Fin 4) = 4 := by simp
  have hC : IsKleinFour C := by
    change IsKleinFour (commutator (alternatingGroup (Fin 4)))
    rw [← alternatingGroup.kleinFour_eq_commutator h₄]
    exact alternatingGroup.kleinFour_isKleinFour h₄
  let D := C.map A.subtype
  let : D.Normal := inferInstance
  let H := D.map e.symm.toMonoidHom
  have hH : H.Normal := (inferInstance : D.Normal).map _ e.symm.surjective
  let eH := (C.equivMapOfInjective A.subtype Subtype.val_injective).trans (e.symm.subgroupMap D)
  exact ⟨H,hH,⟨(Nat.card_congr eH.toEquiv).symm.trans hC.card_four,
    (Monoid.exponent_eq_of_mulEquiv eH).symm.trans hC.exponent_two⟩⟩

end TP144.Qu.Octahedral

#print axioms TP144.Qu.Octahedral.alphabet_of_normal_klein
#print axioms TP144.Qu.Octahedral.normal_klein_of_projective_symmetric

