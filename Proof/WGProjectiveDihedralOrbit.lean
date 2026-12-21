module

public import Proof.WGProjectiveLines
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.Tactic.Group

@[expose] public section

/-! A two-point orbit forces a dihedral projective quotient in degree two. -/
noncomputable section
open scoped LinearAlgebra.Projectivization
namespace TotalProduct.Irrep
open MulAction Projectivization

private theorem iso_of_cyclic_and_involution {K : Type*} [Group K]
    (H : Subgroup K) (hc : IsCyclic H) (s : K) (hsn : s ∉ H) (hs : s*s = 1)
    (hcover : ∀ g : K, g ∈ H ∨ s*g ∈ H) (hconj : ∀ g : H, s*(g : K)*s⁻¹ = (g : K)⁻¹) :
    Nonempty (K ≃* DihedralGroup (Nat.card H)) := by
  let m := Nat.card H
  let E := zmodCyclicMulEquiv hc
  let i (j : ZMod m) : K := E (Multiplicative.ofAdd j)
  have hi₁ : i 0 = 1 := congrArg Subtype.val E.map_one
  have hiAdd (a b : ZMod m) : i (a+b) = i a * i b :=
    congrArg Subtype.val (E.map_mul (Multiplicative.ofAdd a) (Multiplicative.ofAdd b))
  have hiNeg (a : ZMod m) : i (-a) = (i a)⁻¹ :=
    congrArg Subtype.val (E.map_inv (Multiplicative.ofAdd a))
  have hmem (a : ZMod m) : i a ∈ H := (E (Multiplicative.ofAdd a)).property
  have hi (a b : ZMod m) (h : i a = i b) : a = b :=
    congrArg Multiplicative.toAdd (E.injective (Subtype.ext h))
  have hswap (a : ZMod m) : i a*s = s*(i a)⁻¹ := by
    have he : s*i a*s⁻¹ = (i a)⁻¹ := hconj (E (Multiplicative.ofAdd a))
    calc
      i a*s = s*(s*i a*s⁻¹)*s*s := by
        calc
          _ = (s*s)*(i a)*(s⁻¹*s)*s := by rw [hs,inv_mul_cancel,one_mul,mul_one]
          _ = _ := by group
      _ = s*(i a)⁻¹ := by rw [he,mul_assoc (s*(i a)⁻¹),hs,mul_one]
  let f : DihedralGroup m →* K :=
    { toFun := fun j => match j with
      | DihedralGroup.r a => i a
      | DihedralGroup.sr a => s*i a
      map_one' := hi₁
      map_mul' := by
        intro a b
        cases a <;> cases b
        · exact hiAdd _ _
        · rename_i a b
          rw [DihedralGroup.r_mul_sr]
          change s*i (b-a) = i a * (s*i b)
          rw [← mul_assoc,hswap,mul_assoc,← hiNeg,← hiAdd,sub_eq_add_neg,add_comm b]
        · rename_i a b
          rw [DihedralGroup.sr_mul_r]
          change s*i (a+b) = (s*i a)*i b
          rw [hiAdd,mul_assoc]
        · rename_i a b
          rw [DihedralGroup.sr_mul_sr]
          change i (b-a) = (s*i a)*(s*i b)
          calc
            _ = i (-a)*i b := by rw [← hiAdd,sub_eq_add_neg,add_comm b]
            _ = s*(i a*s)*i b := by rw [hswap,hiNeg,← mul_assoc s s,hs,one_mul]
            _ = _ := by group }
  have hcross (a b : ZMod m) : i a ≠ s*i b := by
    intro h
    apply hsn
    have he : s = i a*(i b)⁻¹ := by rw [h,mul_assoc,mul_inv_cancel,mul_one]
    rw [he]
    exact H.mul_mem (hmem a) (H.inv_mem (hmem b))
  have hinj : Function.Injective f := by
    intro a b h
    cases a <;> cases b
    · exact congrArg DihedralGroup.r (hi _ _ h)
    · exact (hcross _ _ h).elim
    · exact (hcross _ _ h.symm).elim
    · exact congrArg DihedralGroup.sr (hi _ _ (mul_left_cancel h))
  have hsur : Function.Surjective f := by
    intro g
    rcases hcover g with hh | hh
    · obtain ⟨a,ha⟩ := E.surjective ⟨g,hh⟩
      exact ⟨DihedralGroup.r (Multiplicative.toAdd a),congrArg Subtype.val ha⟩
    · obtain ⟨a,ha⟩ := E.surjective ⟨s*g,hh⟩
      refine ⟨DihedralGroup.sr (Multiplicative.toAdd a),?_⟩
      change s*(E a : K) = g
      rw [ha, ← mul_assoc,hs,one_mul]
  exact ⟨(MulEquiv.ofBijective f ⟨hinj,hsur⟩).symm⟩

variable {G : Type*} [Group G] [Fintype G] (X : Irrep G)

theorem projective_orbit_gt_one (hd : X.d = 2) (x : ℙ ℂ X.V) :
    letI := X.projectiveLineAction
    1 < Nat.card (orbit (G ⧸ X.scalarSubgroup) x) := by
  let K := G ⧸ X.scalarSubgroup
  let : MulAction K (ℙ ℂ X.V) := X.projectiveLineAction
  let : Finite (orbit K x) := Finite.of_surjective
    (fun g : K => (⟨g • x,g,rfl⟩ : orbit K x)) (by rintro ⟨y,g,hg⟩; exact ⟨g,Subtype.ext hg⟩)
  let : Nonempty (orbit K x) := ⟨⟨x,mem_orbit_self x⟩⟩
  by_contra! hh
  change Nat.card (orbit K x) ≤ 1 at hh
  have hp : 0 < Nat.card (orbit K x) := Nat.card_pos
  have h1 : (orbit K x).ncard = 1 := by rw [← Nat.card_coe_set_eq]; omega
  obtain ⟨y,hy⟩ := Set.ncard_eq_one.mp h1
  have hxy : x=y := Set.mem_singleton_iff.mp (hy ▸ mem_orbit_self x)
  have hfix (g : G) : QuotientGroup.mk' X.scalarSubgroup g • x = x :=
    (Set.mem_singleton_iff.mp (hy ▸ mem_orbit x (QuotientGroup.mk' X.scalarSubgroup g))).trans hxy.symm
  let L : Subrepresentation X.ρ :=
    ⟨x.submodule, fun g v hv => by
      rw [x.submodule_eq, Submodule.mem_span_singleton] at hv ⊢
      obtain ⟨a,ha⟩ := hv
      obtain ⟨b,hb⟩ := (X.projective_fixes_iff g x).mp (hfix g)
      exact ⟨a*b, by rw [← ha,map_smul,hb,smul_smul]⟩⟩
  have hL : Module.finrank ℂ L.toSubmodule = 1 := x.finrank_submodule
  rcases eq_bot_or_eq_top L with h | h
  · rw [h] at hL
    change Module.finrank ℂ (⊥ : Submodule ℂ X.V) = 1 at hL
    simp at hL
  · rw [h] at hL
    change Module.finrank ℂ (⊤ : Submodule ℂ X.V) = 1 at hL
    have ht : Module.finrank ℂ X.V = 1 := by simpa using hL
    have hd' : Module.finrank ℂ X.V = 2 := hd
    omega

set_option maxHeartbeats 850000 in
theorem dihedral_of_projective_two_orbit (hd : X.d = 2) (x : ℙ ℂ X.V)
    (hx : letI := X.projectiveLineAction; Nat.card (orbit (G ⧸ X.scalarSubgroup) x) = 2) :
    ∃ m : ℕ, Nat.card (G ⧸ X.scalarSubgroup) = 2*m ∧
      Nonempty ((G ⧸ X.scalarSubgroup) ≃* DihedralGroup m) := by
  classical
  let K := G ⧸ X.scalarSubgroup
  let q := QuotientGroup.mk' X.scalarSubgroup
  let : MulAction K (ℙ ℂ X.V) := X.projectiveLineAction
  have hx' : (orbit K x).ncard = 2 := hx
  obtain ⟨u,v,huv,he⟩ := Set.ncard_eq_two.mp hx'
  have hxuv : x = u ∨ x = v := by have := mem_orbit_self (M := K) x; simpa [he] using this
  obtain ⟨y,hxy,hO⟩ : ∃ y, x ≠ y ∧ orbit K x = {x,y} := by
    rcases hxuv with rfl | rfl
    · exact ⟨v,huv,he⟩
    · exact ⟨u,huv.symm,he.trans (Set.pair_comm _ _)⟩
  obtain ⟨s,hsx⟩ : y ∈ orbit K x := by simp [hO]
  change s • x = y at hsx
  let H := stabilizer K x
  have hsn : s ∉ H := fun h => hxy (h.symm.trans hsx)
  have hpoints (g : K) {z : ℙ ℂ X.V} (hz : z ∈ orbit K x) : g • z = x ∨ g • z = y := by
    have hh : g • z ∈ orbit K x := by
      obtain ⟨k,hk⟩ := hz
      change k • x = z at hk
      exact ⟨g*k, by change (g*k) • x = g • z; rw [mul_smul,hk]⟩
    simpa [hO] using hh
  have hy : y ∈ orbit K x := by simp [hO]
  have hx₀ : x ∈ orbit K x := mem_orbit_self x
  have hsY : s • y = x := (hpoints s hy).resolve_right (fun he => hxy (by
    have hh := congrArg (s⁻¹ • ·) (hsx.trans he.symm)
    simpa only [inv_smul_smul] using hh))
  have hcover (g : K) : g ∈ H ∨ s*g ∈ H := by
    rcases hpoints g hx₀ with h | h
    · exact Or.inl h
    · exact Or.inr (by change (s*g) • x = x; rw [mul_smul,h,hsY])
  have hfixY (g : H) : (g : K) • y = y := (hpoints g.val hy).resolve_left (fun he => hxy.symm (by
    have hh := congrArg (g.val⁻¹ • ·) (he.trans g.property.symm)
    simpa only [inv_smul_smul] using hh))
  have hli : LinearIndependent ℂ ![x.rep,y.rep] := linearIndependent_pair_iff_ne.mpr hxy
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simpa only [Fintype.card_fin, Irrep.d] using hd.symm)
  have hB (j : Fin 2) : B j = ![x.rep,y.rep] j := by simp [B]
  let F := LinearMap.toMatrixAlgEquiv B
  let M := F.toMonoidHom.comp X.ρ
  have hEntry (a : G) (i j : Fin 2) : M a i j = B.repr (X.ρ a (B j)) i :=
    LinearMap.toMatrix_apply _ _ _ _ _
  let S := H.comap q
  have hdiag (a : S) : ∃ c d : ℂ, M (a : G) = Matrix.diagonal ![c,d] := by
    obtain ⟨c,hc⟩ := (X.projective_fixes_iff a.val x).mp
      (show (q a.val) • x = x from a.property)
    obtain ⟨d,hd⟩ := (X.projective_fixes_iff a.val y).mp (hfixY ⟨q a.val,a.property⟩)
    have hB' (j : Fin 2) : X.ρ a.val (B j) = (![c,d] : Fin 2 → ℂ) j • B j := by
      rw [hB]
      fin_cases j
      · exact hc
      · exact hd
    refine ⟨c,d,?_⟩
    ext i j
    rw [hEntry,hB',map_smul,Finsupp.smul_apply,B.repr_self,Finsupp.single_apply]
    fin_cases i <;> fin_cases j <;> simp [smul_eq_mul]
  let f (j : Fin 2) : S →* ℂ :=
    { toFun := fun a => M a.val j j
      map_one' := by simp [M]
      map_mul' := fun a b => by
        obtain ⟨c,d,ha⟩ := hdiag a
        obtain ⟨e,f,hb⟩ := hdiag b
        change M (a.val*b.val) j j = _
        rw [map_mul,ha,hb,Matrix.diagonal_mul_diagonal]
        simp }
  have f_ne (j : Fin 2) (a : S) : f j a ≠ 0 := by
    intro h
    have he := (f j).map_mul a a⁻¹
    rw [mul_inv_cancel,map_one,h,zero_mul] at he
    exact one_ne_zero he
  let d : S →* ℂ :=
    { toFun := fun a => f 1 a / f 0 a
      map_one' := by simp
      map_mul' := by intro a b; simp only [map_mul]; exact mul_div_mul_comm _ _ _ _ }
  have scalar (a : G) (c : ℂ) (hc : M a = c • 1) : q a = 1 := by
    apply (QuotientGroup.eq_one_iff _).mpr
    apply (X.mem_scalarSubgroup_iff a).mpr
    refine ⟨c,F.injective ?_⟩
    rw [map_smul,map_one]
    exact hc
  let fH : S →* H :=
    { toFun := fun a => ⟨q a.val,a.property⟩
      map_one' := Subtype.ext q.map_one
      map_mul' := fun a b => Subtype.ext (q.map_mul a b) }
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hfH : Function.Surjective fH := by
    intro h
    obtain ⟨a,ha⟩ := hq h.val
    exact ⟨⟨a,show q a ∈ H by rw [ha]; exact h.property⟩,Subtype.ext ha⟩
  have hdker : fH.ker ≤ d.ker := by
    intro a h
    have he : q a.val = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp h)
    obtain ⟨z,hz⟩ := (X.mem_scalarSubgroup_iff _).mp ((QuotientGroup.eq_one_iff _).mp he)
    have hM : M a.val = z • 1 := by
      change F (X.ρ a.val) = _
      rw [hz,map_smul,map_one]
    have hf (i : Fin 2) : f i a = z := by
      change M a.val i i = z
      simp [hM,smul_eq_mul]
    change f 1 a / f 0 a = 1
    rw [hf 1, hf 0, div_self (hf 0 ▸ f_ne 0 a)]
  have hdUker : fH.ker ≤ d.toHomUnits.ker := by
    intro a h
    exact MonoidHom.mem_ker.mpr (Units.ext (MonoidHom.mem_ker.mp (hdker h)))
  let dH := fH.liftOfSurjective hfH ⟨d.toHomUnits,hdUker⟩
  have hdH (a : S) : (dH (fH a) : ℂ) = d a := congrArg Units.val (fH.liftOfRightInverse_comp_apply
    (Function.surjInv hfH) (Function.rightInverse_surjInv hfH) ⟨d.toHomUnits,hdUker⟩ a)
  have hcyc : IsCyclic H := by
    apply isCyclic_of_injective_ringHom ((Units.coeHom ℂ).comp dH)
    rw [injective_iff_map_eq_one]
    intro h hh
    obtain ⟨a,rfl⟩ := hfH h
    change (dH (fH a) : ℂ) = 1 at hh
    rw [hdH] at hh
    have hh' : f 1 a = f 0 a := (div_eq_one_iff_eq (f_ne 0 a)).mp hh
    obtain ⟨c,e,he⟩ := hdiag a
    change M a.val 1 1 = M a.val 0 0 at hh'
    rw [he] at hh'
    have hce : e = c := by simpa using hh'
    subst e
    apply Subtype.ext
    apply scalar _ c
    rw [he]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [smul_eq_mul]
  obtain ⟨b,hb⟩ := hq s
  obtain ⟨c,hc⟩ := (X.projective_smul_eq_iff b x y).mp (by change q b • x = y; rw [hb]; exact hsx)
  obtain ⟨e,he⟩ := (X.projective_smul_eq_iff b y x).mp (by change q b • y = x; rw [hb]; exact hsY)
  have hb' (j : Fin 2) : X.ρ b (B j) = (![c,e] : Fin 2 → ℂ) j • B (1-j) := by
    rw [hB,hB]
    fin_cases j
    · exact hc
    · exact he
  have hM : M b = !![0,e;c,0] := by
    ext i j
    rw [hEntry,hb',map_smul,Finsupp.smul_apply,B.repr_self,Finsupp.single_apply]
    fin_cases i <;> fin_cases j <;> simp [smul_eq_mul]
  have hsquare (g : H) : (s*(g : K))*(s*(g : K)) = 1 := by
    obtain ⟨a,rfl⟩ := hfH g
    obtain ⟨z,w,ha⟩ := hdiag a
    have hprod : M b * M a.val = !![0,e*w;c*z,0] := by
      rw [hM,ha]
      ext i j
      rw [Matrix.mul_diagonal]
      fin_cases i <;> fin_cases j <;> simp
    have hp := scalar ((b*a.val)*(b*a.val)) (c*e*z*w) (by
      simp only [map_mul,hprod]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply,Fin.sum_univ_two,smul_eq_mul] <;> ring)
    change (s*q a.val)*(s*q a.val) = 1
    simpa only [map_mul,hb] using hp
  have hs : s*s = 1 := by simpa using hsquare 1
  have hConj (g : H) : s*(g : K)*s⁻¹ = (g : K)⁻¹ := by
    have hsInv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs
    rw [hsInv]
    apply eq_inv_of_mul_eq_one_left
    simpa only [mul_assoc] using hsquare g
  refine ⟨Nat.card H,?_,iso_of_cyclic_and_involution H hcyc s hsn hs hcover hConj⟩
  have h := Nat.card_congr (orbitProdStabilizerEquivGroup K x)
  rw [Nat.card_prod,hx] at h
  exact h.symm

end TotalProduct.Irrep

#print axioms TotalProduct.Irrep.projective_orbit_gt_one
#print axioms TotalProduct.Irrep.dihedral_of_projective_two_orbit

