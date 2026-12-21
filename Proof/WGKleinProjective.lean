module

public import Proof.WGKleinBasis
public import Proof.WGProjectiveKernel
public import Mathlib.GroupTheory.Coset.Basic

@[expose] public section

/-! The degree-two projective quotient of order four gives the quaternion alphabet. -/

noncomputable section
open Complex

namespace TotalProduct.Klein

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
private theorem normalize_square (Y : Irrep G) (a : G)
    (ha : QuotientGroup.mk' Y.scalarSubgroup a ^ 2 = 1) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ (u • Y.ρ a) * (u • Y.ρ a) = -1 := by
  have he : QuotientGroup.mk' Y.scalarSubgroup (a*a) = QuotientGroup.mk' Y.scalarSubgroup 1 := by
    rw [map_mul, map_one, ← pow_two, ha]
  obtain ⟨z,hz,h⟩ := (Y.projective_eq_iff_unit_smul (a*a) 1).mp he
  have hz₀ : z ≠ 0 := by intro he; simp [he] at hz
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq ((-1 : ℂ)/z) zero_lt_two
  have hun : ‖u‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg u) (by decide : (2 : ℕ) ≠ 0)).mp
    rw [← norm_pow, hu, norm_div, hz, norm_neg, norm_one, div_one]
  refine ⟨u,hun,?_⟩
  rw [smul_mul_smul_comm, ← map_mul, h, map_one, smul_smul, ← pow_two, hu,
    div_mul_cancel₀ _ hz₀, neg_one_smul]

omit [Fintype G] [DecidableEq G] in
private theorem neg_mul_of_scalar_commute (Y : Irrep G) (A B : Module.End ℂ Y.V)
    (hA : A*A = -1) (hB : B*B = -1) (hne : ¬ Commute A B)
    (z : ℂ) (h : A*B = z • (B*A)) : A*B = -(B*A) := by
  have h' : (-B) = (z*z) • (-B) := calc
    _ = (A*A)*B := by rw [hA, neg_one_mul]
    _ = A*(A*B) := mul_assoc _ _ _
    _ = z • ((A*B)*A) := by nth_rw 1 [h]; rw [mul_smul_comm, ← mul_assoc]
    _ = _ := by rw [h, smul_mul_assoc, mul_assoc, hA, mul_neg, mul_one, smul_smul]
  have hn : -B ≠ 0 := by
    intro hzero
    have he : B = 0 := neg_eq_zero.mp hzero
    simp [he] at hB
  have hz : z*z = 1 := smul_left_injective ℂ hn (h'.symm.trans (one_smul ℂ _).symm)
  rcases mul_self_eq_one_iff.mp hz with rfl | rfl
  · exact (hne (show A*B = B*A by simpa using h)).elim
  · simpa using h

omit [DecidableEq G] in
theorem quaternion_alphabet_of_projective_card_four (Y : Irrep G) (hd : Y.d = 2)
    (hn : Nat.card (G ⧸ Y.scalarSubgroup) = 4) :
    ∃ (b : Module.Basis (Fin 2) ℂ Y.V) (q : ℕ) (f : G → Fin 4) (z : G → ℂ),
      (∀ g, ‖z g‖ = 1) ∧
      (∀ g, LinearMap.toMatrix b b (Y.ρ g) = z g • representative (f g)) ∧
      ∀ i : Fin 4, Fintype.card {g // f g = i} = q := by
  classical
  let P := G ⧸ Y.scalarSubgroup
  let : Fintype P := Fintype.ofFinite P
  let p := QuotientGroup.mk' Y.scalarSubgroup
  have hp : Function.Surjective p := QuotientGroup.mk'_surjective _
  have hp4 : Fintype.card P = 4 := by rw [← Nat.card_eq_fintype_card]; exact hn
  let e₀ : Fin 4 ≃ P := (Fintype.equivFinOfCardEq hp4).symm
  let e := e₀.trans (Equiv.swap (e₀ 0) 1)
  have he : e 0 = 1 := by simp [e]
  obtain ⟨a,ha⟩ := hp (e 1)
  obtain ⟨b,hb⟩ := hp (e 2)
  have ha₀ : p a ≠ 1 := fun h => (by decide : (1 : Fin 4) ≠ 0) (e.injective (ha.symm.trans (h.trans he.symm)))
  have hb₀ : p b ≠ 1 := fun h => (by decide : (2 : Fin 4) ≠ 0) (e.injective (hb.symm.trans (h.trans he.symm)))
  have hab₀ : p a ≠ p b := fun h => (by decide : (1 : Fin 4) ≠ 2) (e.injective (ha.symm.trans (h.trans hb)))
  have hs (v : P) : v*v = 1 := by simpa only [pow_two] using Y.projective_sq_eq_one_of_card_four hn v
  have hi (v : P) : v⁻¹ = v := (eq_inv_of_mul_eq_one_right (hs v)).symm
  have hab₁ : p (a*b) ≠ 1 := by
    intro h
    rw [map_mul] at h
    exact hab₀ ((eq_inv_of_mul_eq_one_right h).trans (hi _)).symm
  have hab_a : p (a*b) ≠ p a := by
    rw [map_mul]
    intro h
    exact hb₀ (mul_left_cancel (h.trans (mul_one _).symm))
  have hab_b : p (a*b) ≠ p b := by
    rw [map_mul]
    intro h
    exact ha₀ (mul_right_cancel (h.trans (one_mul _).symm))
  let r : Fin 4 → G := ![1,a,b,a*b]
  have hinj : Function.Injective (p ∘ r) := by
    have hr : p ∘ r = ![1,p a,p b,p (a*b)] := by
      funext i
      fin_cases i <;> first | exact p.map_one | rfl
    rw [hr]
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exfalso
    all_goals
      first
      | exact ha₀ h
      | exact ha₀ h.symm
      | exact hb₀ h
      | exact hb₀ h.symm
      | exact hab₀ h
      | exact hab₀ h.symm
      | exact hab₁ h
      | exact hab₁ h.symm
      | exact hab_a h
      | exact hab_a h.symm
      | exact hab_b h
      | exact hab_b h.symm
  let labels : Fin 4 ≃ P :=
    Equiv.ofBijective (p ∘ r) ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj, by simp [hp4]⟩)
  let f := labels.symm ∘ p
  have hlabel (g : G) : p g = p (r (f g)) := (labels.apply_symm_apply (p g)).symm
  have hscalar (g : G) : ∃ z : ℂ, ‖z‖ = 1 ∧ Y.ρ g = z • Y.ρ (r (f g)) :=
    (Y.projective_eq_iff_unit_smul _ _).mp (hlabel g)
  have hnc : ¬ Commute (Y.ρ a) (Y.ρ b) := by
    intro h
    have h0 (i : Fin 4) : Commute (Y.ρ a) (Y.ρ (r i)) := by
      fin_cases i
      · simp [r]
      · exact Commute.refl _
      · exact h
      · simpa [r] using (Commute.refl (Y.ρ a)).mul_right h
    have hall (g : G) : Commute (Y.ρ a) (Y.ρ g) := by
      obtain ⟨z,_,h⟩ := hscalar g
      rw [h]
      exact (h0 (f g)).smul_right z
    have hm := (Y.mem_scalarSubgroup_iff a).mpr (Y.scalar_of_commutes hall)
    exact ha₀ ((QuotientGroup.eq_one_iff a).mpr hm)
  obtain ⟨u,hu,hA⟩ := normalize_square Y a (Y.projective_sq_eq_one_of_card_four hn (p a))
  obtain ⟨v,hv,hB⟩ := normalize_square Y b (Y.projective_sq_eq_one_of_card_four hn (p b))
  have hu₀ : u ≠ 0 := by intro h; simp [h] at hu
  have hv₀ : v ≠ 0 := by intro h; simp [h] at hv
  let A := u • Y.ρ a
  let B := v • Y.ρ b
  have hnc' : ¬ Commute A B := by
    intro h
    have he := h.eq
    simp only [A,B,smul_mul_smul_comm,mul_comm v u] at he
    exact hnc (smul_right_injective (Module.End ℂ Y.V) (mul_ne_zero hu₀ hv₀) he)
  have hpab : p (a*b) = p (b*a) := by
    rw [map_mul, map_mul]
    calc
      p a * p b = (p a * p b)⁻¹ := (hi _).symm
      _ = p b * p a := by rw [mul_inv_rev, hi, hi]
  obtain ⟨w,hw⟩ := (Y.projective_eq_iff_smul _ _).mp hpab
  have hcomm : A*B = w • (B*A) := by
    dsimp only [A,B]
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← map_mul, ← map_mul, hw, smul_smul, smul_smul]
    exact congrArg (fun z : ℂ => z • Y.ρ (b*a)) (by ring)
  obtain ⟨d, hda, hdb, hdab⟩ := quaternion_basis hd A B hA hB
    (neg_mul_of_scalar_commute Y A B hA hB hnc' w hcomm)
  let phase : Fin 4 → ℂ := ![1,u⁻¹,v⁻¹,u⁻¹*v⁻¹]
  have hphase (i : Fin 4) : ‖phase i‖ = 1 := by
    fin_cases i <;> simp [phase, norm_inv, hu, hv]
  have hda' : Y.ρ a = u⁻¹ • A := by simp [A, inv_smul_smul₀ hu₀]
  have hdb' : Y.ρ b = v⁻¹ • B := by simp [B, inv_smul_smul₀ hv₀]
  have hmatrix (i : Fin 4) : LinearMap.toMatrix d d (Y.ρ (r i)) = phase i • representative i := by
    fin_cases i
    · simp [r,phase,representative, TP144.spin, Matrix.one_fin_two]
    · change LinearMap.toMatrix d d (Y.ρ a) = u⁻¹ • representative 1
      rw [hda', map_smul, hda]
    · change LinearMap.toMatrix d d (Y.ρ b) = v⁻¹ • representative 2
      rw [hdb', map_smul, hdb]
    · change LinearMap.toMatrix d d (Y.ρ (a*b)) = (u⁻¹*v⁻¹) • representative 3
      rw [map_mul, hda', hdb', smul_mul_smul_comm, map_smul, hdab]
  let z (g : G) := (hscalar g).choose * phase (f g)
  refine ⟨d, Fintype.card Y.scalarSubgroup, f, z, ?_, ?_, ?_⟩
  · intro g
    rw [show z g = _ from rfl, norm_mul, (hscalar g).choose_spec.1, hphase, one_mul]
  · intro g
    rw [(hscalar g).choose_spec.2, map_smul, hmatrix, smul_smul]
  · intro i
    have he (g : G) : f g = i ↔ p g = labels i := labels.symm_apply_eq
    have heq : p.ker = Y.scalarSubgroup := QuotientGroup.ker_mk' _
    exact Fintype.card_congr ((Equiv.subtypeEquivRight he).trans
      ((MonoidHom.fiberEquivKerOfSurjective hp (labels i)).trans
        (Equiv.subtypeEquivRight fun g => by rw [heq])))

theorem load_lt_two_of_projective_card_four (Y : Irrep G) (hd : Y.d = 2)
    (hn : Nat.card (G ⧸ Y.scalarSubgroup) = 4) : load Y < 2 := by
  obtain ⟨b,q,f,z,hz,hr,hcard⟩ := quaternion_alphabet_of_projective_card_four Y hd hn
  exact load_lt_two_of_quaternion_alphabet Y hd b q f z hz hr hcard

theorem load_eq_zero_order36_of_projective_card_four (Y : Irrep G) (hd : Y.d = 2)
    (hn : Nat.card (G ⧸ Y.scalarSubgroup) = 4) (hn₃₆ : Fintype.card G = 36) : load Y = 0 := by
  obtain ⟨b,q,f,z,hz,hr,hcard⟩ := quaternion_alphabet_of_projective_card_four Y hd hn
  have hq := card_of_uniform q f hcard
  have he : q = 9 := by omega
  subst q
  exact load_eq_zero_of_odd_alphabet Y b 9 (by decide) f z hz hr hcard

omit [DecidableEq G] in
theorem not_tetra_of_projective_card_four (Y : Irrep G)
    (hn : Nat.card (G ⧸ Y.scalarSubgroup) = 4) : ¬ TensorTest.Tetra Y := by
  rintro ⟨hd, ⟨Z,hZ,hχ⟩, _⟩
  classical
  let : Fintype (commutator G) := Fintype.ofFinite _
  have hk (u : commutator G) : Z.χ u = 3 := by
    obtain ⟨z,hz⟩ := (Y.mem_scalarSubgroup_iff u).mp
      (Y.commutator_le_scalar_of_projective_card_four hn u.property)
    have h₁ : Y.χ u = z * 2 := by
      rw [Irrep.χ, Representation.character, hz, map_smul, LinearMap.trace_one, smul_eq_mul]
      exact congrArg (fun n : ℕ => z*(n : ℂ)) hd
    have h₂ : z * Y.χ (u : G)⁻¹ = 2 := by
      have he : z • Y.ρ (u : G)⁻¹ = (1 : Module.End ℂ Y.V) := by
        rw [← one_mul (Y.ρ (u : G)⁻¹), ← smul_mul_assoc, ← hz, ← map_mul, mul_inv_cancel, map_one]
      have ht := congrArg (LinearMap.trace ℂ Y.V) he
      rw [map_smul, LinearMap.trace_one, smul_eq_mul] at ht
      change z * Y.χ (u : G)⁻¹ = _ at ht
      exact ht.trans (congrArg (fun n : ℕ => (n : ℂ)) hd)
    have ht := hχ (u : G)
    change Y.χ u * Y.χ (u : G)⁻¹ = _ at ht
    rw [h₁, mul_right_comm z 2, h₂] at ht
    linear_combination -ht
  have hs := Z.sum_commutator (1 : G)
  simp only [one_mul, hZ, ite_eq_right (by decide : (3 : ℕ) ≠ 1), hk, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hs
  have hpos : (0 : ℂ) ≠ (Fintype.card (commutator G) : ℂ) :=
    (Nat.cast_ne_zero.mpr Fintype.card_pos.ne').symm
  exact hpos ((mul_eq_zero.mp hs).resolve_right (by norm_num)).symm

end TotalProduct.Klein

#print axioms TotalProduct.Klein.load_lt_two_of_projective_card_four
#print axioms TotalProduct.Klein.load_eq_zero_order36_of_projective_card_four
#print axioms TotalProduct.Klein.not_tetra_of_projective_card_four
