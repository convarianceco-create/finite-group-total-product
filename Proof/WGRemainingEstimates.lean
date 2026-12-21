module

public import Proof.WGOrdinaryHigher
public import Proof.WGThreeOrder27
public import Proof.KernelCore

@[expose] public section

/-! The residual inputs to the global bound after the arbitrary-degree estimate. -/

noncomputable section
namespace TotalProduct

open TensorTest

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

structure RemainingEstimates (G : Type*) [Group G] [Fintype G] [DecidableEq G] : Prop where
  ordinaryTwo : ∀ Y : Irrep G, ¬ Tetra Y → Y.d = 2 → Fintype.card G ≠ 36 →
    load Y ≤ 2005/1000
  thirtysixTwo : Fintype.card G = 36 → ∀ Y : Irrep G, ¬ Tetra Y → Y.d = 2 →
    load Y ≤ 1710/1000
  smallThree : Fintype.card G < 36 → Fintype.card G ≠ 27 →
    ∀ Y : Irrep G, Y.d = 3 →
      (¬ ∃ F : Finset G, F.card = 3 ∧
        ∀ g ∈ F, ∃ z : ℂ, Y.ρ g = z • (1 : Module.End ℂ Y.V)) →
      load Y ≤ 2005/1000
  exceptional : ∀ Y : Irrep G, Tetra Y → load Y ≤ 2 * halfCap (Fintype.card G)
  noncriticalTwo : (∃ X : Irrep G, Tetra X) → ∀ Y : Irrep G, Y.d = 2 → ¬ Tetra Y →
    load Y ≤ 2
  smallRotation : (∃ X : Irrep G, Tetra X) → Nat.card (commutator G) = 8 →
    Fintype.card G < 168 → Fintype.card G ≠ 144 →
    ∀ Y : Irrep G, Y.d = 3 → load Y ≤ thirdCap (Fintype.card G)

theorem estimates_of_remaining (h : RemainingEstimates G) : Estimates G where
  ordinary :=
    { regular := by
        intro Y ht h1 h20 h36
        have hp := Y.d_pos
        by_cases h2 : Y.d = 2
        · exact h.ordinaryTwo Y ht h2 h36
        by_cases h3 : Y.d = 3
        · by_cases hn : 39 ≤ Fintype.card G
          · linarith [Y.three_load_from39 h3 hn]
          by_cases h27 : Fintype.card G = 27
          · linarith [Y.three_load27 h3 h27]
          have hdvd : 3 ∣ Fintype.card G := h3 ▸ Y.degree_dvd
          by_cases hf : ∃ F : Finset G, F.card = 3 ∧
              ∀ g ∈ F, ∃ z : ℂ, Y.ρ g = z • (1 : Module.End ℂ Y.V)
          · obtain ⟨F, hs, hF⟩ := hf
            exact (Y.three_load_with_three_scalars h3 h36 F hs hF).le
          · exact h.smallThree (by omega) h27 Y h3 hf
        · exact Y.higher_load_ordinary (by omega) h20
      twenty := fun hn Y hd => (Y.load_degree4_order20 hd hn).le
      thirtysix3 := fun hn Y hd => (Y.three_load36 hd hn).le
      thirtysixOther := by
        intro hn Y ht h1 h3
        have hp := Y.d_pos
        by_cases h2 : Y.d = 2
        · exact h.thirtysixTwo hn Y ht h2
        · exact (Y.higher_load_order36 (by omega) hn).le }
  exceptional := h.exceptional
  noncriticalTwo := h.noncriticalTwo
  high := fun hn Y hd => (Y.load_large hd hn).le
  high48 := fun hn Y hd => Y.load_at_48 hn hd
  rotation := by
    intro hx hc h144 Y hy
    by_cases hn : 168 ≤ Fintype.card G
    · have h24 : Fintype.card G ≠ 24 := by omega
      have h48 : Fintype.card G ≠ 48 := by omega
      simpa only [thirdCap, ite_eq_right h24, ite_eq_right h48] using (Y.three_load_rotation_tail hy hn).le
    · exact h.smallRotation hx hc (by omega) h144 Y hy

theorem exclude_other_of_remaining (h : RemainingEstimates G) (hne : ¬ TP144.Candidate G) :
    score G < Cstar ∧ (Fintype.card G ≠ 144 → score G < 2021551/1000000) :=
  exclude_other (estimates_of_remaining h) hne

end TotalProduct

#print axioms TotalProduct.estimates_of_remaining
#print axioms TotalProduct.exclude_other_of_remaining
