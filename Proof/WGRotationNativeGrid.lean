module

public import Proof.WGRotationGridSmall
public import Proof.WGSmallDegreeReduction

@[expose] public section

/-! Exact integer comparisons for the finite rotation grids. -/

namespace TP144.Rot

private theorem nativeGrid96 : gridCheck 8 2 1000000 := gridCheck96

private theorem nativeGrid120 : gridCheck 10 2 1000000 := gridCheck120

#print axioms nativeGrid96
#print axioms nativeGrid120

theorem rotationGridChecksNative : RotationGridChecks :=
  ⟨gridCheck24, gridCheck48, gridCheck72, nativeGrid96, nativeGrid120⟩

theorem rotation_estimate_native {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (X Y : TotalProduct.Irrep G) (hx : TotalProduct.TensorTest.Tetra X)
    (hc : Nat.card (commutator G) = 8) (hne : Fintype.card G ≠ 144) (hd : Y.d = 3) :
    TotalProduct.load Y ≤ TotalProduct.thirdCap (Fintype.card G) :=
  rotation_of_grid_checks rotationGridChecksNative X Y hx hc hne hd

end TP144.Rot

namespace TotalProduct

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem estimates_of_small_degree_native (h : SmallDegreeEstimates G) : Estimates G :=
  estimates_of_small_degree_and_grid h TP144.Rot.rotationGridChecksNative

end TotalProduct

#print axioms TP144.Rot.rotationGridChecksNative
#print axioms TP144.Rot.rotation_estimate_native
#print axioms TotalProduct.estimates_of_small_degree_native
