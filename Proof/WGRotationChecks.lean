module

public import Proof.WGRotationGrid
public import Proof.KernelCore

@[expose] public section

/-! The small-order rotation inequalities once the representation has a uniform model. -/

namespace TP144.Rot
open TotalProduct

def gridCheck (q a b : ℕ) : Prop :=
  3^(3*(12*q)) * (b*(uniformGridSum q).natAbs)^8 < (a*(3*(12*q).factorial))^8

structure RotationGridChecks : Prop where
  grid24 : gridCheck 2 64 1000
  grid48 : gridCheck 4 1 1000
  grid72 : gridCheck 6 2 1000000
  grid96 : gridCheck 8 2 1000000
  grid120 : gridCheck 10 2 1000000

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem load_lt_of_gridCheck (Y : Irrep G) (q a d : ℕ)
    (hq : 0 < q) (hq' : q ≤ 12) (hn : Fintype.card G = 12*q) (hd : 0 < d)
    (hb : ‖Y.bias‖ = ((uniformTraceSum q (12*q-2)).natAbs : ℝ) / (3*(12*q).factorial))
    (h : gridCheck q a d) : load Y < (a : ℝ)/d := by
  have hY : 0 ≤ load Y := mul_nonneg (scale_pos _).le (norm_nonneg _)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hden : (0 : ℝ) < 3*(12*q).factorial := by positivity
  have hc : (3 : ℝ)^(3*(12*q)) * ((d : ℝ)*((uniformGridSum q).natAbs : ℝ))^8 <
      ((a : ℝ)*(3*(12*q).factorial))^8 := by
    unfold gridCheck at h
    exact_mod_cast h
  apply (pow_lt_pow_iff_left₀ hY (by positivity) (by decide : (8 : ℕ) ≠ 0)).mp
  rw [load, mul_pow, scale_pow, hn, hb, ← uniformGridSum_eq q hq hq',
    div_pow, div_pow, ← mul_div_assoc, div_lt_div_iff₀ (pow_pos hden _) (pow_pos hd' _)]
  simp only [mul_pow] at hc ⊢
  convert hc using 1
  ring

theorem load_lt_thirdCap_of_integer (hv : RotationGridChecks)
    {q : ℕ} (hq : q = 2 ∨ q = 4 ∨ q = 6 ∨ q = 8 ∨ q = 10)
    (Y : Irrep G) (hn : Fintype.card G = 12*q)
    (hb : ‖Y.bias‖ = ((uniformTraceSum q (12*q-2)).natAbs : ℝ) / (3*(12*q).factorial)) :
    load Y < thirdCap (Fintype.card G) := by
  have hc := load_lt_of_gridCheck Y q
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · simpa [hn, thirdCap] using hc 64 1000 (by decide) (by decide) hn (by decide) hb hv.grid24
  · simpa [hn, thirdCap] using hc 1 1000 (by decide) (by decide) hn (by decide) hb hv.grid48
  · simpa [hn, thirdCap] using hc 2 1000000 (by decide) (by decide) hn (by decide) hb hv.grid72
  · simpa [hn, thirdCap] using hc 2 1000000 (by decide) (by decide) hn (by decide) hb hv.grid96
  · simpa [hn, thirdCap] using hc 2 1000000 (by decide) (by decide) hn (by decide) hb hv.grid120

theorem load_lt_thirdCap_of_uniform (hv : RotationGridChecks)
    {q : ℕ} (hq : q = 2 ∨ q = 4 ∨ q = 6 ∨ q = 8 ∨ q = 10)
    (Y : Irrep G) (hd : Y.d = 3) (b : Module.Basis (Fin 3) ℂ Y.V)
    (f : G → Symbol) (z : G → ℂ) (hz : ∀ g, ‖z g‖ = 1)
    (hr : ∀ g, LinearMap.toMatrix b b (Y.ρ g) = z g • T (rep (f g)))
    (hcard : ∀ s : Symbol, Fintype.card {g // f g = s} = q) :
    load Y < thirdCap (Fintype.card G) :=
  load_lt_thirdCap_of_integer hv hq Y (card_eq_uniform_rotation f q hcard)
    (norm_bias_eq_uniform_integer Y hd b f z hz hr q hcard)

theorem small_rotation_of_uniform (hv : RotationGridChecks) (X Z : Irrep G) (hx : TensorTest.Tetra X)
    (hcomm : Nat.card (commutator G) = 8) (hlo : Fintype.card G < 168) (hne : Fintype.card G ≠ 144)
    (hd : Z.d = 3) (b : Module.Basis (Fin 3) ℂ Z.V)
    (f : G → Symbol) (z : G → ℂ) (hz : ∀ g, ‖z g‖ = 1)
    (hr : ∀ g, LinearMap.toMatrix b b (Z.ρ g) = z g • T (rep (f g)))
    (q : ℕ) (hcard : ∀ s : Symbol, Fintype.card {g // f g = s} = q) :
    ∀ Y : Irrep G, Y.d = 3 → load Y ≤ thirdCap (Fintype.card G) := by
  have hn := card_eq_uniform_rotation f q hcard
  have hdvd := (sizeFacts G).divides X hx
  have hp : 0 < Fintype.card G := Fintype.card_pos
  have hq : q = 2 ∨ q = 4 ∨ q = 6 ∨ q = 8 ∨ q = 10 := by omega
  exact small_rotation X hx hcomm ⟨Z, hd, (load_lt_thirdCap_of_uniform hv hq Z hd b f z hz hr hcard).le⟩

end TP144.Rot

#print axioms TP144.Rot.load_lt_thirdCap_of_uniform
#print axioms TP144.Rot.small_rotation_of_uniform
