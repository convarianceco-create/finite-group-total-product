module

public import Proof.WGRotationGrid24

@[expose] public section

/-! Kernel verification of the next two finite rotation comparisons. -/

namespace TP144.Rot
set_option maxHeartbeats 2500000

theorem gridCheck_of_value {q a b u : ℕ} (h : (uniformGridSum q).natAbs = u)
    (hc : 3^(3*(12*q)) * (b*u)^8 < (a*(3*(12*q).factorial))^8) : gridCheck q a b :=
  (congrArg (fun v => 3^(3*(12*q)) * (b*v)^8 < (a*(3*(12*q).factorial))^8) h).mpr hc

set_option maxRecDepth 16384 in
theorem gridCheck48 : gridCheck 4 1 1000 := by
  have h : (uniformGridSum 4).natAbs =
      31461824865900895923642390218379575458529280000000 := by decide +kernel
  exact gridCheck_of_value h (by decide +kernel)

set_option maxRecDepth 16384 in
theorem gridCheck72 : gridCheck 6 2 1000000 := by
  have h : (uniformGridSum 6).natAbs =
      32092522320675895085992048168151193275813990689203023098371281722149961728000000000000 := by
    decide +kernel
  exact gridCheck_of_value h (by decide +kernel)

end TP144.Rot

#print axioms TP144.Rot.gridCheck48
#print axioms TP144.Rot.gridCheck72
