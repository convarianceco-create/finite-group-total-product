module

public import Proof.WGOctahedralAnalytic
public import Proof.WGOctahedralModel

@[expose] public section

/-! The octahedral estimate on the actual ordering bias. -/
noncomputable section
namespace TP144.Qu.Octahedral
open TotalProduct Polar Finset MvPolynomial

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

private theorem scaleFactor (r : ℕ) : scale (2*(24*r)) * ((2:ℝ)^(28*r))⁻¹ = octaScale^r := by
  have hs : scale (2*(24*r)) = (3:ℝ)^(18*r) := by
    unfold scale
    rw [← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  rw [hs,octaScale,pow_mul (3:ℝ),pow_mul (2:ℝ),div_pow,div_eq_mul_inv]

theorem load_of_octahedral_alphabet (Y : Irrep G) (hd : Y.d = 2) (B : Module.Basis (Fin 2) ℂ Y.V)
    (q : ℕ) (hq : 0 < q) (he : Even q) (f : G → Fin 24) (z : G → ℂ)
    (hz : ∀ g, ‖z g‖ = 1)
    (hm : ∀ g, LinearMap.toMatrix B B (Y.ρ g) = z g • letter (f g))
    (hcard : ∀ j : Fin 24, Fintype.card {g // f g = j} = q) :
    load Y ≤ 672/1000 := by
  classical
  have hn : Fintype.card G = 24*q := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f),Fintype.card_sigma]
    simp [hcard]
  obtain ⟨r,hr⟩ := he
  have hpos : 0 < r := by omega
  have hq' : q = 2*r := by omega
  have hn' : Fintype.card G = 2*(24*r) := by rw [hn,hq']; ring
  have hbias := Y.norm_bias_eq_pair_of_uniform B f letter z hz hm q hcard
  rw [hd,Nat.cast_ofNat,hn',hq',pair_normalized_even,rawOctahedral_even,
    scaledTrace_pair_square_moment (squaredOctahedral r) (squaredOctahedral_homogeneous r)] at hbias
  have hf : 0 < (2 * ((2*(24*r)).factorial : ℝ)) := by positivity
  simp only [norm_mul,norm_inv,norm_pow,Complex.norm_ofNat,Complex.norm_natCast] at hbias
  have hb : ‖Y.bias‖ = ((2:ℝ)^(28*r))⁻¹ *
      ‖moment true (squareDirection (traceAmplitude (24*r) (squaredOctahedral r)))‖ := by
    rw [hbias]
    field_simp
  rw [load,hn',hb,← mul_assoc,scaleFactor]
  have hnorm : ‖(octaScale^r : ℝ)‖ = octaScale^r := Real.norm_of_nonneg (by unfold octaScale; positivity)
  have hh := scaledMomentPoly_norm_bound r hpos
  rw [scaledMomentPoly,C_mul',map_smul,smul_eq_mul,norm_mul,Complex.norm_real,hnorm] at hh
  exact hh

theorem load_of_projective_symmetric (Y : Irrep G) (hd : Y.d = 2)
    (he : Nonempty ((G ⧸ Y.scalarSubgroup) ≃* Equiv.Perm (Fin 4))) : load Y ≤ 672/1000 := by
  obtain ⟨e⟩ := he
  have hn : Nat.card (G ⧸ Y.scalarSubgroup) = 24 := by
    rw [Nat.card_congr e.toEquiv,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
    decide
  obtain ⟨H,hN,hH⟩ := normal_klein_of_projective_symmetric Y e
  let : H.Normal := hN
  let : IsKleinFour H := hH
  obtain ⟨B,q,f,z,hq,he,hz,hm,hcard⟩ := alphabet_of_normal_klein Y hd hn H
  exact load_of_octahedral_alphabet Y hd B q hq he f z hz hm hcard

open scoped LinearAlgebra.Projectivization in
theorem load_of_projective_order_twenty_four (Y : Irrep G) (hd : Y.d = 2)
    (hn : Nat.card (G ⧸ Y.scalarSubgroup) = 24)
    (hD : ∀ m : ℕ, 3 ≤ m → ¬ Nonempty ((G ⧸ Y.scalarSubgroup) ≃* DihedralGroup m)) :
    load Y ≤ 672/1000 := by
  let : Fintype (G ⧸ Y.scalarSubgroup) := Fintype.ofFinite _
  let : MulAction (G ⧸ Y.scalarSubgroup) (ℙ ℂ Y.V) := Y.projectiveLineAction
  have hshort (x : ℙ ℂ Y.V) : 2 < Nat.card (MulAction.orbit (G ⧸ Y.scalarSubgroup) x) := by
    by_contra! hx
    have h₁ := Y.projective_orbit_gt_one hd x
    obtain ⟨m,hm,he⟩ := Y.dihedral_of_projective_two_orbit hd x (by omega)
    exact hD m (by omega) he
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact load_of_projective_symmetric Y hd
    (ProjectiveOrbits.symmetric_of_order_twenty_four hn (Y.projective_fixed_points_two hd) hshort)

end TP144.Qu.Octahedral

#print axioms TP144.Qu.Octahedral.load_of_projective_symmetric
#print axioms TP144.Qu.Octahedral.load_of_projective_order_twenty_four

