module
public import LogRank.ScalePass.Bins

/-! Output errors and the allowance passed to the smaller problem. -/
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

variable (hn' : 21 ≤ n)

lemma word_total : Major (wordLoss m (h.pass hn').total) (level A U 210) := by
  have hm : Major (10*(m+1:ℝ)) (level A U 208) :=
    Major.cheap (by positivity) (by
      linarith only [h.degree_small,h.lad.base_le (show 1 ≤ 208 by decide)])
  have ht := (h.total hn').add_same (Major.one.mono (h.lad.pos 208).le)
  have hx := (hm.mul ht).mono (show _ ≤ level A U 209 by
    linarith only [h.lad.factor 208,h.lad.ge 208])
  have he : ((10*(m+1):ℕ):ℝ) ≤ A := by push_cast; exact h.degree_small
  exact (hx.pow _).mono (h.lad.amp he (by positivity) le_rfl)

lemma approximate :
    wordLoss m (h.pass hn').total * (h.pass hn').trimError (exp (-level A U 222)) ≤
      exp (-level A U 20)/2 := by
  have hp : Major ((h.pass hn').p+2:ℝ) (level A U 208) := by
    change Major ((arity (n+m):ℝ)+2) _
    exact Major.cheap (by positivity) (by
      linarith only [h.bound_p,h.lad.base_le (show 1 ≤ 208 by decide)])
  have ht := ((h.total hn').mul hp).mul (Major.exp_self (-level A U 222))
  rw [le_div_iff₀ zero_lt_two]
  refine ((((h.word_total hn').mul ht).mul Major.two).mono ?_).le
  linarith only [h.lad.mono (show 208 ≤ 210 by decide),
    h.lad.mono (show 20 ≤ 210 by decide),h.lad.rise (show 210 < 222 by decide),h.lad.ge 210]

lemma recurse :
    (h.pass hn').total^m * exp (-level A U 250) ≤ exp (-level A U 20)/2 := by
  have hm : (m:ℝ) ≤ A := by linarith only [h.bound_m]
  have ht := ((h.total hn').pow m).mono (h.lad.amp hm (by positivity) le_rfl)
  rw [le_div_iff₀ zero_lt_two]
  refine (((ht.mul (Major.exp_self _)).mul Major.two).mono ?_).le
  linarith only [h.lad.mono (show 20 ≤ 209 by decide),h.lad.rise (show 209 < 250 by decide),
    h.lad.ge 209]

lemma first (ha : 1/10 ≤ a) :
    10*(n+2:ℝ)*(s.T^9*(4*s.K^(-a/3))/exp (-level A U 222)^2) ≤ 1/4 := by
  have hi : Major (exp (-level A U 222)^2)⁻¹ ((2:ℕ)*level A U 222) := by
    rw [← inv_pow,← exp_neg,neg_neg]
    exact (Major.exp_self _).pow 2
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
  refine ((h.list_size.mul ((h.save (by decide : 9 ≤ 20) ha).div hi)).mul four_major).le_one ?_
  push_cast
  linarith only [h.lad.mono (show 2 ≤ 242 by decide),h.lad.mono (show 222 ≤ 242 by decide),
    h.lad.ge 242]

lemma all_bins (ha : 1/10 ≤ a) :
    10*(n+2:ℝ)*W*(h.pass hn').count*exp (-(s.K^(a/2))) ≤ 1/4 := by
  have hg := alpha_rate s
  unfold base at hg
  have hm := h.reserves.many (show s.α ≤ a/2 by linarith only [hg,ha])
  have ht := (h.list_size.mul h.width).mul (h.bins hn')
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
  exact ((ht.mul (Major.exp_self _)).mul four_major).le_one (by
    linarith only [hm,h.lad.mono (show 2 ≤ 242 by decide),h.lad.ge 242,h.lad.start 242])

end Plan

end LogRank.ScalePass
