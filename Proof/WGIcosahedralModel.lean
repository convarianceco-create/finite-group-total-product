module

public import Proof.WGIcosahedralGenerators
public import Proof.WGIcosahedralLetters
public import Proof.WGIcosahedralPairBasis

@[expose] public section

/-! Every actual degree-two representation with projective image \(A_5\)
has uniform fibers in the sixty-letter quaternion model. -/
noncomputable section
namespace TP144.Qu.Icosahedral

open TotalProduct Matrix

variable {G : Type*} [Group G] [Fintype G]

private theorem phase_ne_zero {z : ℂ} (h : ‖z‖ = 1) : z ≠ 0 := fun hz => by simp [hz] at h

private theorem det_neg_two (M : ComplexMatrix) : (-M).det = M.det := by
  rw [Matrix.det_neg,Fintype.card_fin]
  norm_num

private theorem aligned_generators (Y : Irrep G) (hd : Y.d = 2)
    (a b : G)
    (ha : orderOf (QuotientGroup.mk' Y.scalarSubgroup a) = 2)
    (hb : orderOf (QuotientGroup.mk' Y.scalarSubgroup b) = 3)
    (hab : orderOf (QuotientGroup.mk' Y.scalarSubgroup (a*b)) = 5) :
    ∃ (B : Module.Basis (Fin 2) ℂ Y.V) (e : Bool) (u v : ℂ), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      LinearMap.toMatrix B B (u • Y.ρ a) = letter (twoLabel e) ∧
      LinearMap.toMatrix B B (v • Y.ρ b) = letter threeLabel := by
  let D := Module.finBasisOfFinrankEq ℂ Y.V hd
  let M := (LinearMap.toMatrixAlgEquiv D).toMonoidHom.comp Y.ρ
  let p := QuotientGroup.mk' Y.scalarSubgroup
  have hne (g : G) {k : ℕ} (hg : orderOf (p g) = k) (hk : k ≠ 1) :
      p g ≠ 1 := fun h => hk (hg.symm.trans (orderOf_eq_one_iff.mpr h))
  obtain ⟨u,hu,huD⟩ := det_one_phase Y D a
  have hua : (u • M a).trace = 0 := by
    obtain ⟨z,hz⟩ := scalar_power_of_projective_power Y D 2
      (orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq ha)) u
    exact trace_zero_of_square_scalar (nonscalar_of_projective_ne_one Y D (hne a ha (by decide))
      (phase_ne_zero hu)) hz
  have hbdata : ∃ v : ℂ, ‖v‖ = 1 ∧ (v • M b).det = 1 ∧ (v • M b).trace = 1 := by
    obtain ⟨v,hv,hvd⟩ := det_one_phase Y D b
    change (v • M b).det = 1 at hvd
    obtain ⟨z,hz⟩ := scalar_power_of_projective_power Y D 3
      (orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hb)) v
    have ht := trace_sq_of_cube_scalar hvd
      (nonscalar_of_projective_ne_one Y D (hne b hb (by decide)) (phase_ne_zero hv)) hz
    have hsq : (v • M b).trace^2 = (1 : ℂ)^2 := ht.trans (by norm_num)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact ⟨v,hv,hvd,h⟩
    · exact ⟨-v,by simpa using hv,by rw [neg_smul,det_neg_two,hvd],by rw [neg_smul,Matrix.trace_neg,h,neg_neg]⟩
  obtain ⟨v,hv,hvD,hvb⟩ := hbdata
  let t := ((u • M a)*(v • M b)).trace
  have hmul : (u • M a)*(v • M b) = (u*v) • M (a*b) := by
    rw [smul_mul_smul_comm,map_mul]
  change (u • M a).det = 1 at huD
  have ht : t^4-3*t^2+1 = 0 := by
    have hdet : ((u*v) • M (a*b)).det = 1 := by rw [← hmul,Matrix.det_mul,huD,hvD,one_mul]
    obtain ⟨z,hz⟩ := scalar_power_of_projective_power Y D 5
      (orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hab)) (u*v)
    change ((u*v) • M (a*b))^5 = z • (1 : ComplexMatrix) at hz
    have hh := trace_poly_of_fifth_scalar hdet
      (nonscalar_of_projective_ne_one Y D (hne (a*b) hab (by decide))
        (mul_ne_zero (phase_ne_zero hu) (phase_ne_zero hv))) hz
    simpa only [← hmul,t] using hh
  have hchoose : ∃ e : Bool, ∃ w : ℂ, ‖w‖ = 1 ∧ (w • M a).det = 1 ∧
      (w • M a).trace = 0 ∧
      ((w • M a)*(v • M b)).trace = (letter (twoLabel e)*letter threeLabel).trace := by
    have hneg : (((-u) • M a)*(v • M b)).trace = -t := by
      rw [neg_smul,neg_mul,Matrix.trace_neg]
    have hnD : ((-u) • M a).det = 1 := by rw [neg_smul,det_neg_two,huD]
    have hnT : ((-u) • M a).trace = 0 := by rw [neg_smul,Matrix.trace_neg,hua,neg_zero]
    rcases trace_fifth_values t ht with h | h | h | h
    · exact ⟨false,-u,by simpa using hu,hnD,hnT,by rw [hneg,h,generator_product_trace]; rfl⟩
    · exact ⟨false,u,hu,huD,hua,by rw [generator_product_trace]; exact h⟩
    · exact ⟨true,u,hu,huD,hua,by rw [generator_product_trace]; exact h⟩
    · exact ⟨true,-u,by simpa using hu,hnD,hnT,by rw [hneg,h,neg_neg,generator_product_trace]; rfl⟩
  obtain ⟨e,w,hw,hwD,hwa,hwt⟩ := hchoose
  let t' := ((w • M a)*(v • M b)).trace
  have ht' : t'^2 ≠ 3 := by
    have hp : (QuotientGroup.mk' Y.scalarSubgroup (a*b))^5 = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hab)
    have he : (w • M a)*(v • M b) = (w*v) • M (a*b) := by rw [smul_mul_smul_comm,map_mul]
    have hdet : ((w*v) • M (a*b)).det = 1 := by rw [← he,Matrix.det_mul,hwD,hvD,one_mul]
    obtain ⟨z,hz⟩ := scalar_power_of_projective_power Y D 5 hp (w*v)
    have hh := trace_poly_of_fifth_scalar hdet
      (nonscalar_of_projective_ne_one Y D (hne (a*b) hab (by decide))
        (mul_ne_zero (phase_ne_zero hw) (phase_ne_zero hv))) hz
    change ((w*v) • M (a*b)).trace^4-3*((w*v) • M (a*b)).trace^2+1 = 0 at hh
    rw [← he] at hh
    change t'^4-3*t'^2+1 = 0 at hh
    intro h
    rw [show t'^4 = (t'^2)^2 by ring,h] at hh
    norm_num at hh
  have hm (z : ℂ) (g : G) : LinearMap.toMatrix D D (z • Y.ρ g) = z • M g :=
    map_smul (LinearMap.toMatrix D D) z _
  obtain ⟨B,hA,hB⟩ := realize_pair_in_basis D (w • Y.ρ a) (v • Y.ρ b)
    (letter (twoLabel e)) (letter threeLabel) ht'
    (by rw [hm]; exact hwa) (two_letter_trace e)
    (by rw [hm]; exact hvb) three_letter_trace
    (by rw [hm,hm]) hwt.symm
    (by rw [hm]; exact hwD) (letter_det _)
    (by rw [hm]; exact hvD) (letter_det _)
  exact ⟨B,e,w,v,hw,hv,hA,hB⟩

private theorem normalize_alphabet (Y : Irrep G) (hd : Y.d = 2)
    (E : (G ⧸ Y.scalarSubgroup) ≃* alternatingGroup (Fin 5)) :
    ∃ (B : Module.Basis (Fin 2) ℂ Y.V), ∀ g : G, ∃ i : Label, ∃ z : ℂ,
      ‖z‖ = 1 ∧ LinearMap.toMatrix B B (Y.ρ g) = z • letter i := by
  let K := G ⧸ Y.scalarSubgroup
  let p := QuotientGroup.mk' Y.scalarSubgroup
  obtain ⟨a,b,ha,hb,hab,hgen⟩ := ProjectiveOrbits.generators_of_alternating_five E
  obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective Y.scalarSubgroup a
  obtain ⟨y,hy⟩ := QuotientGroup.mk'_surjective Y.scalarSubgroup b
  have hxy : p (x*y) = a*b := by rw [map_mul]; exact congrArg₂ (· * ·) hx hy
  obtain ⟨B,e,u,v,hu,hv,hxB,hyB⟩ := aligned_generators Y hd x y
    (hx ▸ ha) (hy ▸ hb) (hxy ▸ hab)
  let F := LinearMap.toMatrixAlgEquiv B
  let M := F.toMonoidHom.comp Y.ρ
  have hxM : M x = u⁻¹ • letter (twoLabel e) := by
    change F (u • Y.ρ x) = _ at hxB
    rw [map_smul] at hxB
    rw [← hxB,inv_smul_smul₀ (phase_ne_zero hu)]
    rfl
  have hyM : M y = v⁻¹ • letter threeLabel := by
    change F (v • Y.ρ y) = _ at hyB
    rw [map_smul] at hyB
    rw [← hyB,inv_smul_smul₀ (phase_ne_zero hv)]
    rfl
  have hgen' : Submonoid.closure ({a,b} : Set K) = ⊤ := by
    rw [← Subgroup.closure_toSubmonoid_of_finite,hgen]
    rfl
  let good (k : K) := ∀ g : G, p g = k → ∃ i : Label, ∃ z : ℂ, ‖z‖ = 1 ∧ M g = z • letter i
  have good₀ : good 1 := by
    intro g hg
    obtain ⟨z,hz,he⟩ := (Y.projective_eq_iff_unit_smul g 1).mp (by rwa [map_one])
    refine ⟨identityLabel,z,hz,?_⟩
    change F (Y.ρ g) = _
    rw [he,map_smul,map_one,map_one,identity_letter]
  have good_step (x₀ : G) (r : K) (hx₀ : p x₀ = r)
      (i : Label) (c : ℂ) (hc : ‖c‖ = 1) (hxc : M x₀ = c • letter i)
      (hclosure : ∀ j : Label, ∃ l : Label,
        letter i*letter j = letter l ∨ letter i*letter j = -letter l)
      (k : K) (hk : good k) : good (r*k) := by
    intro g hg
    have hp : p (x₀⁻¹*g) = k := by rw [map_mul,map_inv,hx₀,hg,← mul_assoc,inv_mul_cancel,one_mul]
    obtain ⟨j,d,hd,hj⟩ := hk _ hp
    have hM : M g = (c*d) • (letter i*letter j) := by
      rw [← smul_mul_smul_comm,← hxc,← hj,← map_mul,mul_inv_cancel_left]
    obtain ⟨l,hl | hl⟩ := hclosure j
    · exact ⟨l,c*d,by rw [norm_mul,hc,hd,one_mul],hM.trans (by rw [hl])⟩
    · exact ⟨l,-(c*d),by rw [norm_neg,norm_mul,hc,hd,one_mul],hM.trans (by rw [hl,smul_neg,neg_smul])⟩
  have hgood (k : K) : good k := by
    refine Submonoid.induction_of_closure_eq_top_left (motive := good) hgen' k good₀ ?_
    intro r hr s hs
    rcases (show r = a ∨ r = b from by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hr)
      with rfl | rfl
    · exact good_step x r hx _ _ (by rw [norm_inv,hu,inv_one]) hxM
        (fun j => (generators_left_closed j e).1) s hs
    · exact good_step y r hy _ _ (by rw [norm_inv,hv,inv_one]) hyM
        (fun j => (generators_left_closed j e).2) s hs
  exact ⟨B,fun g => hgood (p g) g rfl⟩

omit [Fintype G] in
private theorem scalar_card_even_of_anticommute (Y : Irrep G)
    (B : Module.Basis (Fin 2) ℂ Y.V) (x y : G)
    (hanti : LinearMap.toMatrix B B (Y.ρ x) * LinearMap.toMatrix B B (Y.ρ y) =
      -(LinearMap.toMatrix B B (Y.ρ y) * LinearMap.toMatrix B B (Y.ρ x))) :
    Even (Nat.card Y.scalarSubgroup) := by
  let F := LinearMap.toMatrixAlgEquiv B
  let M := F.toMonoidHom.comp Y.ρ
  let k := (x*y)*(y*x)⁻¹
  have hM : M k = -1 := by
    change M (x*y*(y*x)⁻¹) = _
    rw [map_mul M (x*y),map_mul M x y]
    change M x*M y = -(M y*M x) at hanti
    rw [hanti,← map_mul M y x,neg_mul,← map_mul,mul_inv_cancel,map_one]
  have hk : Y.ρ k = -1 := by
    apply F.injective
    rw [map_neg,map_one]
    exact hM
  let c : Y.scalarSubgroup := ⟨k,(Y.mem_scalarSubgroup_iff k).mpr ⟨-1,by rw [hk,neg_one_smul]⟩⟩
  have hpow : (-1 : Module.End ℂ Y.V)^(Nat.card Y.scalarSubgroup) = 1 := by
    rw [← hk,← map_pow]
    have hc : k^(Nat.card Y.scalarSubgroup) = 1 :=
      congrArg Subtype.val (pow_card_eq_one' (x := c))
    rw [hc,map_one]
  rcases Nat.even_or_odd (Nat.card Y.scalarSubgroup) with he | ho
  · exact he
  · rw [ho.neg_pow,one_pow] at hpow
    have hh := smul_left_injective ℂ (one_ne_zero : (1 : Module.End ℂ Y.V) ≠ 0)
      (show (-1 : ℂ) • (1 : Module.End ℂ Y.V) = (1 : ℂ) • 1 from by simpa using hpow)
    norm_num at hh

theorem alphabet_of_projective_alternating_five (Y : Irrep G) (hd : Y.d = 2)
    (e : (G ⧸ Y.scalarSubgroup) ≃* alternatingGroup (Fin 5)) :
    ∃ (B : Module.Basis (Fin 2) ℂ Y.V) (q : ℕ) (f : G → Label) (z : G → ℂ),
      0 < q ∧ Even q ∧ (∀ g, ‖z g‖ = 1) ∧
      (∀ g, LinearMap.toMatrix B B (Y.ρ g) = z g • letter (f g)) ∧
      ∀ j : Label, Fintype.card {g // f g = j} = q := by
  classical
  let K := G ⧸ Y.scalarSubgroup
  let p := QuotientGroup.mk' Y.scalarSubgroup
  let : Fintype K := Fintype.ofFinite _
  let : Fintype Y.scalarSubgroup := Fintype.ofFinite _
  have hp : Function.Surjective p := QuotientGroup.mk'_surjective _
  obtain ⟨B,hB⟩ := normalize_alphabet Y hd e
  choose f z hz hm using hB
  let F := LinearMap.toMatrixAlgEquiv B
  let M := F.toMonoidHom.comp Y.ρ
  have hsame {x y : G} (h : f x = f y) : p x = p y := by
    apply (Y.projective_eq_iff_smul x y).mpr
    refine ⟨z x / z y,F.injective ?_⟩
    rw [map_smul]
    change M x = (z x/z y) • M y
    rw [show M x = _ from hm x,show M y = _ from hm y,h,smul_smul,div_mul_cancel₀ _ (phase_ne_zero (hz y))]
  let s := Function.surjInv hp
  have hs (k : K) : p (s k) = k := Function.rightInverse_surjInv hp k
  let c : K → Label := f ∘ s
  have hC : Function.Injective c := fun a b hc => by
    have hh := hsame hc
    simpa only [hs a,hs b] using hh
  have hcard : Fintype.card K = Fintype.card Label := by
    rw [← Nat.card_eq_fintype_card,Nat.card_congr e.toEquiv,nat_card_alternatingGroup,
      Nat.card_eq_fintype_card,Fintype.card_fin]
    decide +kernel
  let U := Equiv.ofBijective c ((Fintype.bijective_iff_injective_and_card c).mpr ⟨hC,hcard⟩)
  have hU (g : G) : U (p g) = f g := by
    obtain ⟨a,ha⟩ := U.surjective (f g)
    have hh : p (s a) = p g := hsame ha
    rw [hs a] at hh
    exact hh ▸ ha
  have hf : Function.Surjective f := by
    intro j
    obtain ⟨a,ha⟩ := U.surjective j
    exact ⟨s a,by rw [← hU,hs,ha]⟩
  obtain ⟨x,hx⟩ := hf (axisLabel 0)
  obtain ⟨y,hy⟩ := hf (axisLabel 1)
  have heven : Even (Nat.card Y.scalarSubgroup) := by
    apply scalar_card_even_of_anticommute Y B x y
    rw [hm x,hm y,hx,hy,smul_mul_smul_comm,smul_mul_smul_comm,mul_comm (z y),axes_anticommute,smul_neg]
  refine ⟨B,Fintype.card Y.scalarSubgroup,f,z,Fintype.card_pos,?_,hz,hm,?_⟩
  · simpa only [Nat.card_eq_fintype_card] using heven
  · intro j
    have hF (g : G) : f g = j ↔ p g = U.symm j := by
      rw [← hU]
      exact U.eq_symm_apply.symm
    exact Fintype.card_congr ((Equiv.subtypeEquivRight hF).trans
      ((MonoidHom.fiberEquivKerOfSurjective hp _).trans
        (Equiv.subtypeEquivRight fun g => by rw [QuotientGroup.ker_mk'])))

end TP144.Qu.Icosahedral

#print axioms TP144.Qu.Icosahedral.alphabet_of_projective_alternating_five
