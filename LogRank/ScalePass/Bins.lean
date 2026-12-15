module
public import LogRank.ScalePass.Small

/-! Controlling terminal dimensions, the number of bins and raw coefficients. -/
@[expose] public section
noncomputable section
namespace LogRank.ScalePass
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleNumbers

variable {s : Stage} {A U W δ a b x y u v : ℝ} {n m i j k p q : ℕ}

namespace Plan
variable (h : Plan s m A n U W δ)
include h

lemma p_le : (arity (n+m):ℝ) ≤ A := by linarith only [h.bound_p]

lemma p_plus : ((arity (n+m)+1:ℕ):ℝ) ≤ A := by push_cast; linarith only [h.bound_p]

lemma mid_le : (halfSize n:ℝ)+2 ≤ A := by
  linarith only [h.bound_n,Nat.cast_le (α := ℝ) |>.mpr (half_le h.hn)]

lemma tier_small (k : ℕ) : (h.tier k).W ≤ s.T :=
  h.width_bound ((h.tier_width k).mono (h.lad.mono (by decide)))

lemma list_size : Major (10*(n+2:ℝ)) (level A U 2) :=
  Major.cheap (by positivity) (by
    linarith only [h.bound_n,h.lad.base_le (show 1 ≤ 1 by decide),
      h.lad.factor 1,h.lad.pos 1])

lemma fields : W+10*(n+2:ℝ)^2 ≤ exp (level A U 250) := by
  have hh : Major ((n:ℝ)+2) (level A U 2) := Major.cheap (by positivity)
    (by linarith only [h.bound_n,h.lad.base_le (show 1 ≤ 2 by decide)])
  have ht := h.list_size.mul hh
  rw [sq,← mul_assoc]
  exact ((h.width.add ht h.lad.up.le (by linarith only [h.lad.pos 2])).mono
    (by linarith only [h.lad.start 2,h.lad.rise (show 2 < 250 by decide),h.lad.ge 2])).le

variable (hn' : 21 ≤ n)

lemma dimension_low :
    (h.pass hn').low^((h.pass hn').p+1) ≤ s.K^s.D := by
  have ht := h.power_bound (i := halfSize n+1)
    (by push_cast; linarith only [h.mid_le]) h.p_plus
  rw [pow_succ' s.T] at ht
  have hx := pow_nonneg (zero_le_one.trans s.ht) (halfSize n)
  exact (pow_le_pow_left₀
    (mul_nonneg (zero_le_one.trans (h.tier (halfSize n)).hW) hx)
    (mul_le_mul_of_nonneg_right (h.tier_small _) hx) _).trans ht

lemma output : (h.pass hn').z ≤ s.K^s.D :=
  h.space (i := n+1) (by push_cast; linarith only [h.bound_n])

lemma bins : Major (h.pass hn').count (level A U 2) := by
  have hx : Major ((halfSize n:ℝ)+2) (level A U 1) :=
    Major.cheap (by positivity) (by
      linarith only [h.mid_le,h.lad.base_le (show 1 ≤ 1 by decide)])
  exact (hx.pow _).mono (h.lad.amp h.p_plus (by positivity) le_rfl)

lemma raw_ge : 1 ≤ (h.pass hn').raw :=
  one_le_mul_of_one_le_of_one_le (h.pass hn').depth.hP (one_le_pow₀ (h.pass hn').depth.hS)

lemma raw_bound : Major (h.pass hn').raw (level A U 207) := by
  have hs : Major (h.tier (halfSize n)).S (level A U 205) :=
    (Major.exp_self _).mono (h.slope_bound (Nat.sub_le n (halfSize n)))
  have ht := (hs.pow (arity (n+m))).mono (h.lad.amp h.p_le (by positivity) le_rfl)
  exact ((h.coeff (halfSize n)).mul ht).mono (by
    linarith only [h.lad.mono (show 202 ≤ 206 by decide),h.lad.factor 206,h.lad.pos 206])

lemma total : Major (h.pass hn').total (level A U 208) := by
  have hx : Major 10 10 := Major.cheap (by norm_num) (by norm_num)
  have hy := (h.raw_bound hn').add_same (Major.one.mono (h.lad.pos 207).le)
  exact (((hx.mul h.width).mul (h.bins hn')).mul hy).mono (by
    linarith only [h.lad.start 207,h.lad.mono (show 2 ≤ 207 by decide),
      h.lad.factor 207,h.lad.ge 207])

end Plan

end LogRank.ScalePass
