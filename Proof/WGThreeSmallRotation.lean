module

public import Proof.WGRotationGrid24

@[expose] public section

/-! The degree-three small-order comparisons for the twelve-rotation model. -/
namespace TP144.Rot
open TotalProduct

theorem gridCheck12 : gridCheck 1 1 1 := by
  unfold gridCheck
  decide +kernel

theorem three_load_lt_one_of_small_rotation_model
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (Y : Irrep G) (hd : Y.d = 3) (b : Module.Basis (Fin 3) ℂ Y.V)
    (f : G → Symbol) (z : G → ℂ) (hz : ∀ g, ‖z g‖ = 1)
    (hr : ∀ g, LinearMap.toMatrix b b (Y.ρ g) = z g • T (rep (f g)))
    (q : ℕ) (hq : q = 1 ∨ q = 2)
    (hcard : ∀ s : Symbol, Fintype.card {g // f g = s} = q) : load Y < 1 := by
  have hn := card_eq_uniform_rotation f q hcard
  have hb := norm_bias_eq_uniform_integer Y hd b f z hz hr q hcard
  rcases hq with rfl | rfl
  · simpa using load_lt_of_gridCheck Y 1 1 1 (by decide) (by decide) hn
      (by decide) hb gridCheck12
  · exact (load_lt_of_gridCheck Y 2 64 1000 (by decide) (by decide) hn
      (by decide) hb gridCheck24).trans (by norm_num)

end TP144.Rot

#print axioms TP144.Rot.three_load_lt_one_of_small_rotation_model
