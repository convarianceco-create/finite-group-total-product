module

public import Proof.KernelTetraRows

@[expose] public section

/-! Verification of the forty exact rational values. -/
namespace TP144.Qu
open TotalProduct

set_option maxRecDepth 4096

private theorem tetraTable_checked : let values := tetraMomentTable; ∀ i : Fin 40,
    0 < (row (24*(i.val+1))).2 ∧ tetraHalfLoad (i.val+1) values[i.val]! =
      ((row (24*(i.val+1))).1 : ℚ) / ((row (24*(i.val+1))).2 : ℚ) := by
  dsimp only
  intro i
  have hi : i.val < tetraMomentTable.size := by simp
  rw [getElem!_pos tetraMomentTable i.val hi, tetraMomentTable_get]
  exact tetraRows_checked i

#print axioms tetraTable_checked

theorem tetraHalfLoad_through_960 (r : ℕ) (hr : 1 ≤ r) (hle : r ≤ 40) :
    0 < (row (24*r)).2 ∧ tetraHalfLoad r (tetraMoment r) = ((row (24*r)).1 : ℚ) / ((row (24*r)).2 : ℚ) := by
  let i : Fin 40 := ⟨r-1, by omega⟩
  have hi : i.val+1 = r := by dsimp [i]; omega
  have hsize : i.val < tetraMomentTable.size := by simp
  have hvalue : tetraMomentTable[i.val]! = tetraMoment (i.val+1) :=
    (getElem!_pos tetraMomentTable i.val hsize).trans (tetraMomentTable_get i)
  simpa only [hvalue, hi] using tetraTable_checked i

theorem spinRowCheck_through_960 (r : ℕ) (hr : 1 ≤ r) (hle : r ≤ 40) : spinRowCheck r := by
  obtain ⟨hd, he⟩ := tetraHalfLoad_through_960 r hr hle
  exact spinRowCheck_of_tetraHalfLoad r hr hd he.le

end TP144.Qu

#print axioms TP144.Qu.tetraHalfLoad_through_960
#print axioms TP144.Qu.spinRowCheck_through_960
