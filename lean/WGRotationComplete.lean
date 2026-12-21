import WGRotationConjugationBias
import WGRotationGridSmall
import WGGlobalDegreeReduction

/-! Discharge the rotation field and expose the remaining low-degree inputs. -/

namespace TP144.Rot
open TotalProduct

theorem rotation_estimate {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (X Y : Irrep G) (hx : TensorTest.Tetra X) (hc : Nat.card (commutator G) = 8)
    (hne : Fintype.card G ≠ 144) (hd : Y.d = 3) :
    load Y ≤ thirdCap (Fintype.card G) :=
  rotation_of_grid_checks rotationGridChecks X Y hx hc hne hd

end TP144.Rot

namespace TotalProduct

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem estimates_of_small_degree (h : SmallDegreeEstimates G) : Estimates G :=
  estimates_of_small_degree_and_grid h TP144.Rot.rotationGridChecks

theorem full_conditional_of_small_degree (h : SmallDegreeEstimates G)
    (s : TP144.SpinIntegerCheck) (r : TP144.RotIntegerCheck) :
    Upper G ∧ (Tight G ↔ TP144.Candidate G) ∧
      (Fintype.card G ≠ 144 → score G < 2021551/1000000) :=
  full_conditional (estimates_of_small_degree h) s r

theorem full_conditional_of_global_degree_checked (h : GlobalDegreeEstimates G)
    (hcheck : TP144.Rot.Symmetric.SymmetricIntegerCheck)
    (s : TP144.SpinIntegerCheck) (r : TP144.RotIntegerCheck) :
    Upper G ∧ (Tight G ↔ TP144.Candidate G) ∧
      (Fintype.card G ≠ 144 → score G < 2021551/1000000) :=
  full_conditional_of_global_degree h TP144.Rot.rotationGridChecks hcheck s r

end TotalProduct

#print axioms TP144.Rot.rotation_estimate
#print axioms TotalProduct.estimates_of_small_degree
#print axioms TotalProduct.full_conditional_of_small_degree
#print axioms TotalProduct.full_conditional_of_global_degree_checked
