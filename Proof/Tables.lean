module

public import Proof.Evaluation

@[expose] public section
/-! Integer checks. No interpretation of any table entry as a Fourier coefficient
is part of this module. Outside the forty rows use the target effective tail bound. -/
noncomputable section
namespace TotalProduct
open FiniteChecks
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def row : ℕ → ℕ × ℕ
  | 24 => (a24,d24)
  | 48 => (a48,d48)
  | 72 => (a72,d72)
  | 96 => (a96,d96)
  | 120 => (a120,d120)
  | 144 => (a144,d144)
  | 168 => (a168,d168)
  | 192 => (a192,d192)
  | 216 => (a216,d216)
  | 240 => (a240,d240)
  | 264 => (a264,d264)
  | 288 => (a288,d288)
  | 312 => (a312,d312)
  | 336 => (a336,d336)
  | 360 => (a360,d360)
  | 384 => (a384,d384)
  | 408 => (a408,d408)
  | 432 => (a432,d432)
  | 456 => (a456,d456)
  | 480 => (a480,d480)
  | 504 => (a504,d504)
  | 528 => (a528,d528)
  | 552 => (a552,d552)
  | 576 => (a576,d576)
  | 600 => (a600,d600)
  | 624 => (a624,d624)
  | 648 => (a648,d648)
  | 672 => (a672,d672)
  | 696 => (a696,d696)
  | 720 => (a720,d720)
  | 744 => (a744,d744)
  | 768 => (a768,d768)
  | 792 => (a792,d792)
  | 816 => (a816,d816)
  | 840 => (a840,d840)
  | 864 => (a864,d864)
  | 888 => (a888,d888)
  | 912 => (a912,d912)
  | 936 => (a936,d936)
  | 960 => (a960,d960)
  | _ => (2018,1000)

def halfCap (n : ℕ) : ℝ := (row n).1 / ((row n).2 : ℝ)

def thirdCap (n : ℕ) : ℝ :=
  if n = 24 then 64/1000 else if n = 48 then 1/1000 else 2/1000000

private theorem all_rows : ∀ k : Fin 41,
    0 < (row (24*k.val)).2 ∧ 9 * (row (24*k.val)).2 ≤ 5 * (row (24*k.val)).1 ∧
    (24*k.val ≠ 144 → 100000 * (row (24*k.val)).1 < 202155 * (row (24*k.val)).2) := by
  decide +kernel

theorem row_big {n : ℕ} (h : 960 < n) : row n = (2018,1000) := by
  unfold row
  split <;> first | rfl | omega

theorem halfCap_bounds {n : ℕ} (hd : 24 ∣ n) :
    9/5 ≤ halfCap n ∧ (n ≠ 144 → halfCap n < 202155/100000) := by
  by_cases hn : 960 < n
  · rw [halfCap, row_big hn]; norm_num
  obtain ⟨k,rfl⟩ := hd
  have h := all_rows ⟨k,by omega⟩
  change 0 < (row (24*k)).2 ∧ 9 * (row (24*k)).2 ≤ 5 * (row (24*k)).1 ∧
    (24*k ≠ 144 → 100000 * (row (24*k)).1 < 202155 * (row (24*k)).2) at h
  have hp : 0 < ((row (24*k)).2 : ℝ) := by exact_mod_cast h.1
  unfold halfCap
  constructor
  · rw [div_le_div_iff₀ (by norm_num) hp, mul_comm _ (5:ℝ)]
    exact_mod_cast h.2.1
  intro hne
  rw [div_lt_div_iff₀ hp (by norm_num), mul_comm _ (100000:ℝ)]
  exact_mod_cast h.2.2 hne

theorem halfCap_24 : halfCap 24 < 1817/1000 := by
  change (a24 : ℝ) / d24 < _
  norm_num [a24, d24]

theorem halfCap_48 : halfCap 48 < 1966/1000 := by
  change (a48 : ℝ) / d48 < _
  norm_num [a48, d48]

theorem halfCap_144 : halfCap 144 < Cstar := by
  change (a144 : ℝ) / d144 < _
  norm_num [a144,d144,Cstar,num,den]

theorem row_save {n : ℕ} (hd : 24 ∣ n) (hne : n ≠ 144) :
    halfCap n + 3*thirdCap n/8 < 2021551/1000000 := by
  unfold thirdCap
  split
  · subst n; linarith [halfCap_24]
  split
  · subst n; linarith [halfCap_48]
  linarith [(halfCap_bounds hd).2 hne]

end TotalProduct
