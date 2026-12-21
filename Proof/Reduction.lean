module

public import Proof.NoTetra
public import Proof.WGSyl
public import Proof.DerivedQuaternion
public import Proof.Tables
public import Proof.SmallMass

@[expose] public section

/-! The analytic inputs below are named hypotheses, not asserted lemmas.
We keep the two finite coefficient evaluations separate from the estimate on non-candidates. -/
open scoped Classical
noncomputable section
namespace TotalProduct
open TensorTest TP144
universe u
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]
variable {ι : Type} [Fintype ι]

omit [DecidableEq G] in
theorem candidate_iff : Candidate G ↔
    Fintype.card G = 144 ∧ Nonempty (Q ≃* commutator G) := by
  rw [TP144.classify_iff]
  exact ⟨fun ⟨c,t,⟨e⟩⟩ => ⟨c,t,⟨e.symm⟩⟩, fun ⟨c,t,⟨e⟩⟩ => ⟨c,t,⟨e.symm⟩⟩⟩

theorem candidate_of_saturated (R : ι → Irrep G) (hr : IsRegular R)
    (X : Irrep G) (hx : Tetra X) (hs : 2 * tetraMass R = Fintype.card G)
    (hn : Fintype.card G = 144) : Candidate G := by
  have hh := sat_commutator hx R hr hs
  obtain ⟨e⟩ := derived_quaternion hx hh
  exact candidate_iff.mpr ⟨hn,⟨e.symm⟩⟩

/-- Only per-character estimates appear here. The predicates refer to the
matrix and permutation definitions via Irrep.bias. -/
structure Estimates (G : Type u) [Group G] [Fintype G] [DecidableEq G] : Prop where
  ordinary : OrdinaryEstimates G
  exceptional : ∀ X : Irrep G, Tetra X → load X ≤ 2 * halfCap (Fintype.card G)
  noncriticalTwo : (∃ X : Irrep G, Tetra X) → ∀ X : Irrep G, X.d = 2 → ¬ Tetra X → load X ≤ 2
  high : 72 ≤ Fintype.card G → ∀ X : Irrep G, 3 ≤ X.d →
    load X ≤ 9/(2*Fintype.card G)
  high48 : Fintype.card G = 48 → ∀ X : Irrep G, 3 ≤ X.d → load X ≤ 75/100
  rotation : (∃ X : Irrep G, Tetra X) → Nat.card (commutator G) = 8 →
    Fintype.card G ≠ 144 → ∀ Y : Irrep G, Y.d = 3 → load Y ≤ thirdCap (Fintype.card G)

theorem unsat_small (R : ι → Irrep G) (hr : IsRegular R)
    (hd : ∑ i, (R i).d = Fintype.card G) (X : Irrep G) (hx : Tetra X)
    (h : Estimates G)
    (hn : (Fintype.card G = 24 ∧ tetraMass R ≤ 4) ∨
          (Fintype.card G = 48 ∧ tetraMass R ≤ 16)) :
    score G < 2021551/1000000 := by
  rcases hn with ⟨n,hm⟩|⟨n,hm⟩
  · have hs : 2 * tetraMass R = Fintype.card G := mass24 R hr hx n
    omega
  · have he : Envelope G (1966/1000) 2 (75/100) := by
      refine ⟨fun Y hy => ?_, h.noncriticalTwo ⟨X,hx⟩, h.high48 n⟩
      have hi := h.exceptional Y hy
      rw [n] at hi
      linarith [halfCap_48]
    have hh := scaled_half R hr hd X hx he (by norm_num) (by norm_num)
    have hmr : (tetraMass R : ℝ) ≤ 16 := by exact_mod_cast hm
    rw [n,Nat.cast_ofNat] at hh
    linarith

/-- The two purely algebraic inputs used in this intermediate reduction. -/
structure SizeFacts (G : Type u) [Group G] [Fintype G] [DecidableEq G] : Prop where
  divides : ∀ X : Irrep G, Tetra X → 24 ∣ Fintype.card G
  small : ∀ {ι : Type} [Fintype ι] (R : ι → Irrep G), IsRegular R →
    ∀ X : Irrep G, Tetra X → 2 * tetraMass R ≠ Fintype.card G →
    Fintype.card G < 72 →
    (Fintype.card G = 24 ∧ tetraMass R ≤ 4) ∨
    (Fintype.card G = 48 ∧ tetraMass R ≤ 16)

theorem exclusion (h : Estimates G) (sf : SizeFacts G) (hne : ¬Candidate G) :
    score G < Cstar ∧ (Fintype.card G ≠ 144 → score G < 2021551/1000000) := by
  have hc : (2021551:ℝ)/1000000 < Cstar := by linarith [Cstar_floor]
  by_cases ht : ∃ X : Irrep G, Tetra X
  · obtain ⟨X,hX⟩ := ht
    have hdv := sf.divides X hX
    obtain ⟨ι,inst,R,hd,hr⟩ := regular_decomp G
    by_cases hs : 2 * tetraMass R = Fintype.card G
    · have hn : Fintype.card G ≠ 144 := fun hn =>
        hne (candidate_of_saturated R hr X hX hs hn)
      have hh := sat_commutator hX R hr hs
      have hw := h.rotation ⟨X,hX⟩ hh hn
      have he := lt_of_le_of_lt (bound_saturated R hr X hX hs h.exceptional hw) (row_save hdv hn)
      exact ⟨he.trans hc, fun _ => he⟩
    by_cases h72 : 72 ≤ Fintype.card G
    · have ha := (halfCap_bounds hdv).1
      have he := large_gap R hr hd X hX hdv h72 hs ha
        ⟨h.exceptional,h.noncriticalTwo ⟨X,hX⟩,h.high h72⟩
      have hother (hn : Fintype.card G ≠ 144) : score G < 2021551/1000000 :=
        he.trans (((halfCap_bounds hdv).2 hn).trans (by norm_num))
      refine ⟨?_, hother⟩
      by_cases hn : Fintype.card G = 144
      · rw [hn] at he
        exact he.trans halfCap_144
      exact (hother hn).trans hc
    have he := unsat_small R hr hd X hX h (sf.small R hr X hX hs (lt_of_not_ge h72))
    exact ⟨he.trans hc,fun _ => he⟩
  · have he := ordinary_strict h.ordinary ht
    exact ⟨he.trans hc,fun _ => he⟩

theorem sharp_reduction (h : Estimates G) (sf : SizeFacts G) (e2 : Eval2) (e3 : Eval3) :
    Upper G ∧ (Tight G ↔ Candidate G) ∧
    (Fintype.card G ≠ 144 → score G < 2021551/1000000) := by
  by_cases hw : Candidate G
  · have he := candidate_tight e2 e3 hw
    exact ⟨upper_iff.mpr (tight_iff.mp he).le, iff_of_true he hw,
      fun hne => False.elim (hne (candidate_iff.mp hw).1)⟩
  · have he := exclusion h sf hw
    exact ⟨upper_iff.mpr he.1.le, iff_of_false (fun ht => he.1.ne (tight_iff.mp ht)) hw, he.2⟩

end TotalProduct
