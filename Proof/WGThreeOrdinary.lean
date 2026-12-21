module

public import Proof.WGThreeOrder21Bias
public import Proof.WGThreeOrder24Symmetric
public import Proof.WGThreeOrder30

@[expose] public section

/-! The degree-three ordinary bound with only the order-24 integer check as input. -/
namespace TotalProduct.Irrep
open TP144

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (Y : Irrep G)

theorem three_load_ordinary_of_check (hd : Y.d = 3) (h36 : Fintype.card G ≠ 36)
    (hcheck : Rot.Symmetric.SymmetricIntegerCheck) : load Y ≤ 2005/1000 := by
  by_cases hn : 39 ≤ Fintype.card G
  · linarith [Y.three_load_from39 hd hn]
  by_cases h27 : Fintype.card G = 27
  · linarith [Y.three_load27 hd h27]
  by_cases hos : Fintype.card G = 15 ∨ Fintype.card G = 33
  · exact (Y.three_load_order15_or_33 hd hos).le
  by_cases h12 : Fintype.card G = 12
  · linarith [Rot.three_load_order12 Y hd h12]
  by_cases h18 : Fintype.card G = 18
  · have h := Y.degree_le_two_order18 h18
    omega
  by_cases h21 : Fintype.card G = 21
  · linarith [Rot.Order21.three_load_order21 Y hd h21]
  by_cases h24 : Fintype.card G = 24
  · linarith [Rot.Symmetric.three_load_order24_of_check Y hd h24 hcheck]
  by_cases h30 : Fintype.card G = 30
  · have h := Y.degree_le_two_order30 h30
    omega
  have hdvd : 3 ∣ Fintype.card G := hd ▸ Y.degree_dvd
  have hlo : 12 ≤ Fintype.card G := by
    have h := Y.degree_mul_succ_le_card (by omega)
    simpa only [hd] using h
  omega

end TotalProduct.Irrep

#print axioms TotalProduct.Irrep.three_load_ordinary_of_check
