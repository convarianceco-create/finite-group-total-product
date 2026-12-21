import KernelSymmetricRow0
import KernelSymmetricRow1
import KernelSymmetricRow2
import KernelSymmetricRow3
import KernelSymmetricRow4
import KernelSymmetricRow5

namespace TP144.Rot.Symmetric

theorem symmetricNumerator_checked : symmetricNumerator = 6645797093376000 := by
  let values : Fin 6 → ℤ := ![-779438827870617600,-779438827870617600,-779438827870617600,781654093568409600,781654093568409600,781654093568409600]
  have h (i : Fin 6) : (∑ j, symmetricChunk i j) = values i := by
    fin_cases i
    · exact symmetricRow0_checked
    · exact symmetricRow1_checked
    · exact symmetricRow2_checked
    · exact symmetricRow3_checked
    · exact symmetricRow4_checked
    · exact symmetricRow5_checked
  rw [symmetricNumerator_chunks]
  simp_rw [h]
  decide +kernel

end TP144.Rot.Symmetric

#print axioms TP144.Rot.Symmetric.symmetricNumerator_checked
