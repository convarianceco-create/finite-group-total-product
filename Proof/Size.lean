module

public import Proof.Reduction
public import Proof.SmallMass
public import Proof.DegreeDvd

@[expose] public section

/-! The two algebraic hypotheses singled out in the reduction are theorems. -/
namespace TotalProduct
open TensorTest
universe u

theorem sizeFacts (G : Type u) [Group G] [Fintype G] [DecidableEq G] :
    SizeFacts G where
  divides _ hx := tetra_dvd hx
  small R hr X hx hne hlt := by
    have hp := Fintype.card_pos (α := G)
    have hd := tetra_dvd hx
    have hn : Fintype.card G = 24 ∨ Fintype.card G = 48 := by omega
    rcases hn with hn | hn
    · exact (hne (mass24 R hr hx hn)).elim
    exact Or.inr ⟨hn,le_trans (mass48 R hr hx hn hne) (by decide : 12 ≤ 16)⟩

end TotalProduct

