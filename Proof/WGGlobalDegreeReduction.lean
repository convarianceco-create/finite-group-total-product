module

public import Proof.WGSmallDegreeReduction
public import Proof.WGOrder36Linear
public import Proof.WGThreeOrdinary
public import Proof.WGTwoOddIndex

@[expose] public section

/-! The comparison only needs the common 2.005 bound on noncritical degree-two terms. -/

namespace TotalProduct
open TensorTest TP144

structure GlobalDegreeEstimates (G : Type*) [Group G] [Fintype G] [DecidableEq G] : Prop where
  ordinaryTwo : ∀ Y : Irrep G, ¬ Tetra Y → Y.d = 2 →
    Nat.card (G ⧸ Y.scalarSubgroup) ≠ 4 → 4 ∣ Fintype.card G → load Y ≤ 2005/1000
  exceptional : ∀ Y : Irrep G, Tetra Y → load Y ≤ 2 * halfCap (Fintype.card G)

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

private theorem ordinaryTwo_bound (h : GlobalDegreeEstimates G)
    (Y : Irrep G) (ht : ¬ Tetra Y) (hd : Y.d = 2) : load Y ≤ 2005/1000 := by
  by_cases hn : 4 ∣ Fintype.card G
  · by_cases h₄ : Nat.card (G ⧸ Y.scalarSubgroup) = 4
    · linarith [Klein.load_lt_two_of_projective_card_four Y hd h₄]
    · exact h.ordinaryTwo Y ht hd h₄ hn
  · have h2 : 2 ∣ Fintype.card G := hd ▸ Y.degree_dvd
    rw [Y.two_load_eq_zero_of_card_mod_four_two hd (by omega)]
    norm_num

private theorem ordinary_bound (h : GlobalDegreeEstimates G)
    (hcheck : Rot.Symmetric.SymmetricIntegerCheck)
    (Y : Irrep G) (ht : ¬ Tetra Y) (h1 : Y.d ≠ 1)
    (h20 : Fintype.card G = 20 → Y.d ≠ 4) (h36 : Fintype.card G ≠ 36) : load Y ≤ 2005/1000 := by
  have hp := Y.d_pos
  by_cases h2 : Y.d = 2
  · exact ordinaryTwo_bound h Y ht h2
  by_cases h3 : Y.d = 3
  · exact Y.three_load_ordinary_of_check h3 h36 hcheck
  · exact Y.higher_load_ordinary (by omega) h20

open OrdinaryEstimates in
private theorem ordinary_strict_of_degree (h : GlobalDegreeEstimates G)
    (hcheck : Rot.Symmetric.SymmetricIntegerCheck) (hn : ¬∃ X : Irrep G, Tetra X) :
    score G < 2021551/1000000 := by
  obtain ⟨ι,inst,R,hd,hr⟩ := regular_decomp G
  by_cases h36 : Fintype.card G = 36
  · have hv : 3^2 ∣ weight R 3 := regular_degree_mass_dvd R hr 3
    have hs := weight_pair R hd 3 (by decide)
    have h1 : 2 ≤ weight R 1 := linear_weight_ge_two_order36 R hr h36
    have h3 : weight R 3 ≤ 27 := by omega
    have hother (Y : Irrep G) (hy1 : Y.d ≠ 1) (hy3 : Y.d ≠ 3) : load Y ≤ 2005/1000 := by
      have hp := Y.d_pos
      by_cases h₂ : Y.d = 2
      · exact ordinaryTwo_bound h Y (fun ht => hn ⟨Y,ht⟩) h₂
      · linarith [Y.higher_load_order36 (by omega) h36]
    have hh := budget R hr hd 3 (by decide) (2005/1000) (2118/1000)
      (fun Y hy => (Y.three_load36 hy h36).le) hother
    have l : (2:ℝ) ≤ weight R 1 := by exact_mod_cast h1
    have u : (weight R 3:ℝ) ≤ 27 := by exact_mod_cast h3
    rw [h36,Nat.cast_ofNat] at hh
    linarith
  by_cases h4 : Fintype.card G = 20 ∧ ∃ X : Irrep G, X.d = 4
  · obtain ⟨h20,X,hX⟩ := h4
    have hv : 4^2 ∣ weight R 4 := regular_degree_mass_dvd R hr 4
    have hs := weight_pair R hd 4 (by decide)
    have h16 : weight R 4 ≤ 16 := by omega
    have hh := budget R hr hd 4 (by decide) 0 (2234/1000)
      (fun Y hy => (Y.load_degree4_order20 hy h20).le)
      (fun Y hy hy4 => False.elim (hy4 (order20_degrees R hr hd h20 X hX Y hy)))
    have u : (weight R 4:ℝ) ≤ 16 := by exact_mod_cast h16
    rw [h20,Nat.cast_ofNat] at hh
    linarith
  have hb : score G ≤ 2005/1000 := score_le_of_load (by norm_num)
    (fun Y h1 => ordinary_bound h hcheck Y (fun ht => hn ⟨Y,ht⟩) h1 (fun n d => h4 ⟨n,Y,d⟩) h36)
  linarith

theorem exclusion_of_global_degree (h : GlobalDegreeEstimates G) (hv : Rot.RotationGridChecks)
    (hcheck : Rot.Symmetric.SymmetricIntegerCheck)
    (hne : ¬ Candidate G) :
    score G < Cstar ∧ (Fintype.card G ≠ 144 → score G < 2021551/1000000) := by
  have hc : (2021551:ℝ)/1000000 < Cstar := by linarith [Cstar_floor]
  by_cases ht : ∃ X : Irrep G, Tetra X
  · obtain ⟨X,hX⟩ := ht
    let sf := sizeFacts G
    have hdv := sf.divides X hX
    obtain ⟨ι,inst,R,hd,hr⟩ := regular_decomp G
    by_cases hs : 2 * tetraMass R = Fintype.card G
    · have hn : Fintype.card G ≠ 144 := fun hn =>
        hne (candidate_of_saturated R hr X hX hs hn)
      have hcomm := sat_commutator hX R hr hs
      have hw := fun Y hd => Rot.rotation_of_grid_checks hv X Y hX hcomm hn hd
      have he := lt_of_le_of_lt (bound_saturated R hr X hX hs h.exceptional hw) (row_save hdv hn)
      exact ⟨he.trans hc, fun _ => he⟩
    by_cases h72 : 72 ≤ Fintype.card G
    · let n : ℝ := Fintype.card G
      have hn : 0 < n := by dsimp [n]; positivity
      have hn' : 72 ≤ n := by dsimp [n]; exact_mod_cast h72
      have ha := (halfCap_bounds hdv).1
      have E : Envelope G (halfCap (Fintype.card G)) (2005/1000) (9/(2*n)) :=
        ⟨h.exceptional, fun Y hy ht => ordinaryTwo_bound h Y ht hy,
          fun Y hy => (Y.load_large hy h72).le⟩
      have he := strict_of_gap R hr hd X hX hdv hs E (by positivity)
        ((div_le_iff₀ (by positivity)).mpr (by linarith)) (by linarith)
        (by rw [show n*(9/(2*n)) = 9/2 by field_simp]; linarith)
      have hother (hn : Fintype.card G ≠ 144) : score G < 2021551/1000000 :=
        he.trans (((halfCap_bounds hdv).2 hn).trans (by norm_num))
      refine ⟨?_, hother⟩
      by_cases hn : Fintype.card G = 144
      · rw [hn] at he
        exact he.trans halfCap_144
      exact (hother hn).trans hc
    rcases sf.small R hr X hX hs (by omega) with ⟨hn,_⟩ | ⟨hn,hm⟩
    · exact False.elim (hs (mass24 R hr hX hn))
    · have E : Envelope G (1966/1000) (2005/1000) (75/100) := by
        refine ⟨fun Y hy => ?_, fun Y hy ht => ordinaryTwo_bound h Y ht hy, fun Y hy => Y.load_at_48 hn hy⟩
        have hb := h.exceptional Y hy
        rw [hn] at hb
        linarith [halfCap_48]
      have hh := scaled_half R hr hd X hX E (by norm_num) (by norm_num)
      have hmr : (tetraMass R : ℝ) ≤ 16 := by exact_mod_cast hm
      rw [hn,Nat.cast_ofNat] at hh
      have hb : score G < 2021551/1000000 := by linarith
      exact ⟨hb.trans hc, fun _ => hb⟩
  · have he := ordinary_strict_of_degree h hcheck ht
    exact ⟨he.trans hc,fun _ => he⟩

theorem full_conditional_of_global_degree (h : GlobalDegreeEstimates G)
    (hv : Rot.RotationGridChecks) (hcheck : Rot.Symmetric.SymmetricIntegerCheck)
    (s : SpinIntegerCheck) (r : RotIntegerCheck) :
    Upper G ∧ (Tight G ↔ Candidate G) ∧
      (Fintype.card G ≠ 144 → score G < 2021551/1000000) := by
  by_cases hw : Candidate G
  · have he := candidate_tight (spin_of_check s) (rot_of_check r) hw
    exact ⟨upper_iff.mpr (tight_iff.mp he).le, iff_of_true he hw,
      fun hne => False.elim (hne (candidate_iff.mp hw).1)⟩
  · have he := exclusion_of_global_degree h hv hcheck hw
    exact ⟨upper_iff.mpr he.1.le, iff_of_false (fun ht => he.1.ne (tight_iff.mp ht)) hw, he.2⟩

theorem full_conditional_of_global_degree_tail_grid (h : GlobalDegreeEstimates G)
    (h96 : Rot.gridCheck 8 2 1000000) (h120 : Rot.gridCheck 10 2 1000000)
    (hcheck : Rot.Symmetric.SymmetricIntegerCheck)
    (s : SpinIntegerCheck) (r : RotIntegerCheck) :
    Upper G ∧ (Tight G ↔ Candidate G) ∧
      (Fintype.card G ≠ 144 → score G < 2021551/1000000) :=
  full_conditional_of_global_degree h ⟨Rot.gridCheck24, Rot.gridCheck48, Rot.gridCheck72, h96, h120⟩ hcheck s r

/-- The original Estimates structure requires two stronger ordinary degree-two
inputs in addition to the hypotheses of the sharp comparison. -/
theorem estimates_of_global_degree_and_checks (h : GlobalDegreeEstimates G)
    (h36 : Fintype.card G = 36 → ∀ Y : Irrep G, ¬ Tetra Y → Y.d = 2 →
      Nat.card (G ⧸ Y.scalarSubgroup) ≠ 4 → load Y ≤ 1710/1000)
    (hnon : (∃ X : Irrep G, Tetra X) → ∀ Y : Irrep G, Y.d = 2 → ¬ Tetra Y →
      Nat.card (G ⧸ Y.scalarSubgroup) ≠ 4 → load Y ≤ 2)
    (hv : Rot.RotationGridChecks) (hcheck : Rot.Symmetric.SymmetricIntegerCheck) : Estimates G :=
  estimates_of_small_degree_and_grid
    ⟨fun Y ht hd _ _ => ordinaryTwo_bound h Y ht hd, h36,
      fun hn _ Y hd _ => Y.three_load_ordinary_of_check hd (by omega) hcheck,
      fun Y ht _ => h.exceptional Y ht, hnon⟩ hv

end TotalProduct

#print axioms TotalProduct.exclusion_of_global_degree
#print axioms TotalProduct.full_conditional_of_global_degree
#print axioms TotalProduct.full_conditional_of_global_degree_tail_grid

#print axioms TotalProduct.estimates_of_global_degree_and_checks
