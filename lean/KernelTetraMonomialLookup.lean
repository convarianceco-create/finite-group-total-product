import KernelTetraMonomialData00
import KernelTetraMonomialData01
import KernelTetraMonomialData02
import KernelTetraMonomialData03
import KernelTetraMonomialData04
import KernelTetraMonomialData05
import KernelTetraMonomialData06
import KernelTetraMonomialData07
import KernelTetraMonomialData08
import KernelTetraMonomialData09
import KernelTetraMonomialData10
import KernelTetraMonomialData11
import KernelTetraMonomialData12
import KernelTetraMonomialData13
import KernelTetraMonomialData14
import KernelTetraMonomialData15

namespace TP144.Qu.Kernel

private def momentGroups : Fin 16 → Fin 8 → MonomialRow := ![momentGroup0,momentGroup1,momentGroup2,momentGroup3,momentGroup4,momentGroup5,momentGroup6,momentGroup7,momentGroup8,momentGroup9,momentGroup10,momentGroup11,momentGroup12,momentGroup13,momentGroup14,momentGroup15]

private theorem momentGroups_checked (i : Fin 16) (j : Fin 8) (b : ℕ) :
    readMonomialRow (8*i.val+j.val) (momentGroups i j) b = monomialNumerator (8*i.val+j.val) b := by
  fin_cases i
  · exact momentGroup0_checked j b
  · exact momentGroup1_checked j b
  · exact momentGroup2_checked j b
  · exact momentGroup3_checked j b
  · exact momentGroup4_checked j b
  · exact momentGroup5_checked j b
  · exact momentGroup6_checked j b
  · exact momentGroup7_checked j b
  · exact momentGroup8_checked j b
  · exact momentGroup9_checked j b
  · exact momentGroup10_checked j b
  · exact momentGroup11_checked j b
  · exact momentGroup12_checked j b
  · exact momentGroup13_checked j b
  · exact momentGroup14_checked j b
  · exact momentGroup15_checked j b

def monomialLookup (a b : ℕ) : ℕ :=
  if h : a < 128 then
    readMonomialRow a (momentGroups ⟨a/8, by omega⟩ ⟨a%8, by omega⟩) b
  else fastMonomialNumerator a b

theorem monomialLookup_eq (a b : ℕ) : monomialLookup a b = monomialNumerator a b := by
  unfold monomialLookup
  split_ifs with h
  · have he : 8*(a/8)+a%8 = a := Nat.div_add_mod a 8
    have hm := momentGroups_checked ⟨a/8, by omega⟩ ⟨a%8, by omega⟩ b
    exact (by simpa only [he] using hm)
  · exact fastMonomialNumerator_eq a b

end TP144.Qu.Kernel

#print axioms TP144.Qu.Kernel.monomialLookup_eq
