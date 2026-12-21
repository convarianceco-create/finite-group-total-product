module

public import Proof.KernelTetraRows0
public import Proof.KernelTetraRows1
public import Proof.KernelTetraRows2
public import Proof.KernelTetraRows3
public import Proof.KernelTetraRows4
public import Proof.KernelTetraRows5
public import Proof.KernelTetraRows6
public import Proof.KernelTetraRows7
public import Proof.KernelTetraRows8
public import Proof.KernelTetraRows9

@[expose] public section

namespace TP144.Qu
open TotalProduct

theorem tetraRows_checked (i : Fin 40) : 0 < (row (24*(i.val+1))).2 ∧
    tetraHalfLoad (i.val+1) (tetraMoment (i.val+1)) =
      ((row (24*(i.val+1))).1 : ℚ) / ((row (24*(i.val+1))).2 : ℚ) := by
  fin_cases i
  · exact tetraRow1_checked
  · exact tetraRow2_checked
  · exact tetraRow3_checked
  · exact tetraRow4_checked
  · exact tetraRow5_checked
  · exact tetraRow6_checked
  · exact tetraRow7_checked
  · exact tetraRow8_checked
  · exact tetraRow9_checked
  · exact tetraRow10_checked
  · exact tetraRow11_checked
  · exact tetraRow12_checked
  · exact tetraRow13_checked
  · exact tetraRow14_checked
  · exact tetraRow15_checked
  · exact tetraRow16_checked
  · exact tetraRow17_checked
  · exact tetraRow18_checked
  · exact tetraRow19_checked
  · exact tetraRow20_checked
  · exact tetraRow21_checked
  · exact tetraRow22_checked
  · exact tetraRow23_checked
  · exact tetraRow24_checked
  · exact tetraRow25_checked
  · exact tetraRow26_checked
  · exact tetraRow27_checked
  · exact tetraRow28_checked
  · exact tetraRow29_checked
  · exact tetraRow30_checked
  · exact tetraRow31_checked
  · exact tetraRow32_checked
  · exact tetraRow33_checked
  · exact tetraRow34_checked
  · exact tetraRow35_checked
  · exact tetraRow36_checked
  · exact tetraRow37_checked
  · exact tetraRow38_checked
  · exact tetraRow39_checked
  · exact tetraRow40_checked

end TP144.Qu

#print axioms TP144.Qu.tetraRows_checked
