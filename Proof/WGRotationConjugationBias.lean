module

public import Proof.WGRotationAlphabet
public import Proof.WGRotationChecks
public import Proof.WGRotationGrid48_72
public import Proof.WGThreeTail

@[expose] public section

/-! In the quaternion case the rotation alphabet computes the actual bias. -/

noncomputable section
open TotalProduct Polar Finset

namespace TP144.Rot

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem norm_bias_eq_quaternion_grid (X Y : Irrep G) (hx : TensorTest.Tetra X)
    (hc : Nat.card (commutator G) = 8) (hd : Y.d = 3) :
    ∃ q : ℕ, Fintype.card G = 12*q ∧
      ‖Y.bias‖ = ((uniformTraceSum q (12*q-2)).natAbs : ℝ) / (3*(12*q).factorial) := by
  obtain ⟨E⟩ := TensorTest.derived_quaternion hx hc
  let e := E.symm
  let M := quaternionRotation e
  obtain ⟨f, q, hf, hcard⟩ := quaternionRotation_uniform e
  have hn := card_eq_uniform_rotation f q hcard
  let c := e (QuaternionGroup.a 2)
  have hc₁ : c ≠ 1 := fun h => (by decide : (QuaternionGroup.a 2 : Q) ≠ 1)
    (e.injective (h.trans (map_one e).symm))
  have hc₂ : c*c = 1 := by
    change e _ * e _ = 1
    rw [← map_mul, show (QuaternionGroup.a 2 : Q)*QuaternionGroup.a 2 = 1 by decide, map_one]
  have htrace (u : commutator G) : Matrix.trace (M u) = Y.χ u := by
    obtain ⟨v,rfl⟩ := e.surjective u
    change Matrix.trace (quaternionRotation e (e v : G)) = _
    rw [quaternionRotation_inner, T_trace, TensorTest.rotation_restriction hx hc hc₁ hc₂ Y hd]
    have h₁ : ((e v : commutator G) : G) = 1 ↔ v = 1 := by
      constructor
      · intro h
        exact e.injective ((Subtype.ext h).trans (map_one e).symm)
      · rintro rfl
        simp
    have h₂ : ((e v : commutator G) : G) = (c : G) ↔ v = QuaternionGroup.a 2 := by
      constructor
      · intro h
        exact e.injective (Subtype.ext h)
      · rintro rfl
        rfl
    simp only [← h₁, ← h₂]
    split_ifs <;> ring
  have ht (o : Ordering G) : Matrix.trace (M (outcome o)) = Y.χ (outcome o) := by
    have he : Even (Nat.card (commutator G)) := by rw [hc]; decide
    exact htrace ⟨outcome o, (allowed_even he _).mp (outcome_allowed o)⟩
  have hpair := trace_pair M (full G) (Fintype.card G)
  have hfull (g : G) : full G g = 1 := by
    simp [full, Finsupp.finsetSum_apply, Finsupp.single_apply]
  simp only [fact, hfull, Nat.factorial_one, Nat.cast_one, prod_const_one, one_mul, pow_one] at hpair
  have hp : (∏ g : G, letterForm (M g)) = uniformBlocks q := by
    simp_rw [show ∀ g, M g = T (rep (f g)) from hf]
    have he := (Fintype.prod_fiberwise' f (fun s => letterForm (T (rep s)))).symm
    simp only [prod_const, card_univ, hcard] at he
    exact he.trans (uniform_block_product q)
  rw [hp, coeff_trace_rep] at hpair
  change (∑ o : Ordering G, Matrix.trace (M (outcome o))) =
    pair (Matrix.trace (matrix ^ Fintype.card G)) (uniformBlocks q) at hpair
  simp_rw [ht] at hpair
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  have he : 12*q = (12*q-2)+2 := by omega
  have hw := uniform_pair_trace q (12*q-2)
  rw [← he] at hw
  refine ⟨q, hn, ?_⟩
  rw [Irrep.bias, hd, hpair, hn, hw, norm_div, norm_div, Complex.norm_intCast,
    Complex.norm_natCast, Complex.norm_natCast, Nat.cast_ofNat, Nat.cast_natAbs, Int.cast_abs, div_div]

theorem rotation_order24 (X Y : Irrep G) (hx : TensorTest.Tetra X)
    (hc : Nat.card (commutator G) = 8) (hn : Fintype.card G = 24) (hd : Y.d = 3) :
    load Y < 64/1000 := by
  obtain ⟨q, hq, hb⟩ := norm_bias_eq_quaternion_grid X Y hx hc hd
  have he : q = 2 := by omega
  subst q
  exact load_lt_of_gridCheck Y 2 64 1000 (by decide) (by decide) hq (by decide) hb gridCheck24

theorem rotation_order48_or_72 (X Y : Irrep G) (hx : TensorTest.Tetra X)
    (hc : Nat.card (commutator G) = 8) (hn : Fintype.card G = 48 ∨ Fintype.card G = 72)
    (hd : Y.d = 3) : load Y < thirdCap (Fintype.card G) := by
  obtain ⟨q, hq, hb⟩ := norm_bias_eq_quaternion_grid X Y hx hc hd
  rcases hn with h48 | h72
  · have he : q = 4 := by omega
    subst q
    simpa [h48,thirdCap] using load_lt_of_gridCheck Y 4 1 1000
      (by decide) (by decide) hq (by decide) hb gridCheck48
  · have he : q = 6 := by omega
    subst q
    simpa [h72,thirdCap] using load_lt_of_gridCheck Y 6 2 1000000
      (by decide) (by decide) hq (by decide) hb gridCheck72

/-- All orders in the rotation field, with only the five integer inequalities as inputs. -/
theorem rotation_of_grid_checks (hv : RotationGridChecks) (X Y : Irrep G)
    (hx : TensorTest.Tetra X) (hc : Nat.card (commutator G) = 8)
    (hne : Fintype.card G ≠ 144) (hd : Y.d = 3) :
    load Y ≤ thirdCap (Fintype.card G) := by
  by_cases hlarge : 168 ≤ Fintype.card G
  · have h24 : Fintype.card G ≠ 24 := by omega
    have h48 : Fintype.card G ≠ 48 := by omega
    simpa only [thirdCap, ite_eq_right h24, ite_eq_right h48] using (Y.three_load_rotation_tail hd hlarge).le
  obtain ⟨q, hn, hb⟩ := norm_bias_eq_quaternion_grid X Y hx hc hd
  have hdvd := (sizeFacts G).divides X hx
  have hp : 0 < Fintype.card G := Fintype.card_pos
  have hq : q = 2 ∨ q = 4 ∨ q = 6 ∨ q = 8 ∨ q = 10 := by omega
  exact (load_lt_thirdCap_of_integer hv hq Y hn hb).le

end TP144.Rot

#print axioms TP144.Rot.norm_bias_eq_quaternion_grid
#print axioms TP144.Rot.rotation_order24
#print axioms TP144.Rot.rotation_order48_or_72
#print axioms TP144.Rot.rotation_of_grid_checks
