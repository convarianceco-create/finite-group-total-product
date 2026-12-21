module

public import Proof.WGSpinRowReduction
public import Proof.WGSpinMomentNative
public import Proof.WGGlobalDegreeNative

@[expose] public section

/-! The global reduction after evaluation of all forty tetrahedral rows. -/
namespace TotalProduct
open TP144 TensorTest

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem score_lt_quaternion_through_960 (X : Irrep G) (hx : Tetra X)
    (hc : Nat.card (commutator G) = 8) (hn : Fintype.card G ≤ 960)
    (hne : Fintype.card G ≠ 144) : score G < 2021551/1000000 :=
  score_lt_quaternion_through_960_of_rows Qu.spinRowCheck_through_960 Rot.rotationGridChecksNative X hx hc hn hne

theorem global_of_tetra_moments (tail : Qu.TetraMomentTail)
    (ordinary : ∀ Y : Irrep G, ¬ Tetra Y → Y.d = 2 →
      Nat.card (G ⧸ Y.scalarSubgroup) ≠ 4 → 4 ∣ Fintype.card G → load Y ≤ 2005/1000)
    (other : ∀ Y : Irrep G, Tetra Y → Nat.card (commutator G) ≠ 8 →
      ¬ Nonempty ((G ⧸ Y.scalarSubgroup) ≃* alternatingGroup (Fin 4)) →
        load Y ≤ 2 * halfCap (Fintype.card G)) :
    (3 : ℝ) ^ (3 * Fintype.card G) * D G ^ 8 ≤ Cstar ^ 8 ∧
    (score G = Cstar ↔ ∃ c t : Bool, Nonempty (G ≃* W c t)) ∧
    (Fintype.card G ≠ 144 → score G < 2021551/1000000) :=
  global_of_global_degree (global_degree_estimates_of_tetra_moments Qu.spinRowCheck_through_960 tail ordinary other)

end TotalProduct

#print axioms TotalProduct.score_lt_quaternion_through_960
#print axioms TotalProduct.global_of_tetra_moments
