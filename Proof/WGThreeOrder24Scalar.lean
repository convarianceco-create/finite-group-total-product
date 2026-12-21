module

public import Proof.WGThreeProjectiveDescent
public import Proof.WGThreeOrder12Bias

@[expose] public section

/-! The order-24 degree-three estimate when the scalar kernel has order two. -/
noncomputable section

namespace TP144.Rot
open TotalProduct

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (Y : Irrep G)

theorem three_bias_order24_scalar_two (hd : Y.d = 3) (hn : Fintype.card G = 24)
    (hs : Nat.card Y.scalarSubgroup = 2) :
    Y.bias = (uniformTraceSum 2 (12*2-2) : ℂ) / (3 * ((12*2).factorial : ℂ)) := by
  classical
  let K := G ⧸ Y.scalarSubgroup
  let : Fintype K := Fintype.ofFinite _
  have hK : Fintype.card K = 12 := by
    have h := Y.scalarSubgroup.index_mul_card
    change Nat.card K * Nat.card Y.scalarSubgroup = Nat.card G at h
    rw [Nat.card_eq_fintype_card (α := K), hs, Nat.card_eq_fintype_card (α := G), hn] at h
    omega
  obtain ⟨X, hX, hχ⟩ := Y.three_descends_of_scalar_card_two hd hs
  let p := QuotientGroup.mk' Y.scalarSubgroup
  have hk : Nat.card p.ker = 2 := by rw [show p.ker = Y.scalarSubgroup from QuotientGroup.ker_mk' _, hs]
  exact bias_eq_grid_of_alternating_quotient Y hd X hX hK p
    (QuotientGroup.mk'_surjective _) 2 hk hχ

theorem three_load_order24_scalar_two (hd : Y.d = 3) (hn : Fintype.card G = 24)
    (hs : Nat.card Y.scalarSubgroup = 2) : load Y < 64/1000 := by
  have h : ‖Y.bias‖ = ((uniformTraceSum 2 (12*2-2)).natAbs : ℝ) / (3*(12*2).factorial) := by
    rw [three_bias_order24_scalar_two Y hd hn hs, norm_div, norm_mul, Complex.norm_intCast,
      Complex.norm_ofNat, Complex.norm_natCast, Nat.cast_natAbs, Int.cast_abs]
  exact load_lt_of_gridCheck Y 2 64 1000 (by decide) (by decide) hn (by decide) h gridCheck24

end TP144.Rot

#print axioms TP144.Rot.three_bias_order24_scalar_two
#print axioms TP144.Rot.three_load_order24_scalar_two
