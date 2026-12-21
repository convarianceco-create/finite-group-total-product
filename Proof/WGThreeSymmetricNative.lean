module

public import Proof.KernelSymmetricSum
public import Proof.WGThreeOrder24Symmetric

@[expose] public section

/-! Exact evaluation of the order-24 integer numerator. -/
namespace TP144.Rot.Symmetric

private theorem symmetricNumerator_value : symmetricNumerator = 6645797093376000 :=
  symmetricNumerator_checked

#print axioms symmetricNumerator_value

theorem symmetric_check_native : SymmetricIntegerCheck :=
  symmetric_check_of_value (symmetricNumerator_eq.symm.trans symmetricNumerator_value) (by decide +kernel)

end TP144.Rot.Symmetric

#print axioms TP144.Rot.Symmetric.symmetric_check_native
