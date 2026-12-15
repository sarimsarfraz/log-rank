module
public import LogRank.ScalePass.Remaining

/-! Trimming the terminal raw tensors at high precision. -/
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

lemma alpha_lt : s.a ≤ (h.pass hn').rankRate := by
  have hh := s.ha1
  unfold base at hh
  change s.a ≤ rate m n (halfSize n)
  linarith only [hh,rate_ge m n (halfSize n)]

lemma rescale : Major (h.pass hn').scale (level A U 6) := by
  have hh : s.C*(s.D+1)/(h.pass hn').rankRate ≤ logGain s :=
    div_le_div_of_nonneg_left (mul_nonneg (zero_le_one.trans s.hc)
      (by linarith only [s.hd])) s.ha0 (h.alpha_lt hn')
  exact (Major.exp_self _).mono (hh.trans h.gain)

lemma scales : Major ((h.pass hn').scale^(2*((h.pass hn').p+1))) (level A U 7) := by
  have hp : ((2*((h.pass hn').p+1):ℕ):ℝ) ≤ A := by
    change ((2*(arity (n+m)+1):ℕ):ℝ) ≤ A
    push_cast
    linarith only [h.size,Nat.cast_nonneg (α := ℝ) m,Nat.cast_nonneg (α := ℝ) (arity (n+m))]
  exact ((h.rescale hn').pow _).mono (h.lad.amp hp (by positivity) le_rfl)

lemma initial_term :
    Major (2*(h.pass hn').scale^(2*((h.pass hn').p+1))*(W/s.T)) (-100*level A U 222) := by
  have ht : Major s.T⁻¹ (-1000000*level A U 242) := by
    rw [Stage.T,← rpow_neg s.hk0.le]
    exact h.reserves.drop le_rfl
  exact ((Major.two.mul (h.scales hn')).mul (h.width.div ht)).mono (by
    linarith only [h.lad.start 242,h.lad.mono (show 7 ≤ 242 by decide),
      h.lad.mono (show 222 ≤ 242 by decide),h.lad.ge 242])

lemma trim :
    (h.pass hn').scale^2 *
      ((2*(h.pass hn').scale^(2*((h.pass hn').p+1))*(W/s.T)+2*exp (-level A U 230)^2)*
        (h.pass hn').raw^2+exp (-level A U 230)^2) ≤ exp (-level A U 222)^2 := by
  have hh := h.lad.rise (show 222 < 230 by decide)
  have hj := h.lad.ge 222
  have he : Major (exp (-level A U 230)^2) (-101*level A U 222) := by
    refine ((Major.exp_self _).pow 2).mono ?_
    push_cast
    linarith only [hh,hj]
  have hp := (h.initial_term hn').add_same
    ((Major.two.mul he).mono (by linarith only [hj]))
  have hr := hp.mul ((h.raw_bound hn').pow 2)
  have ht := h.lad.mono (show 207 ≤ 222 by decide)
  have hx := hr.mono (show _ ≤ -90*level A U 222 by push_cast; linarith only [ht,hj])
  have hy := hx.add_same (he.mono (by linarith only [hj]))
  rw [← exp_nat_mul (-level A U 222)]
  refine ((((h.rescale hn').pow 2).mul hy).mono ?_).le
  push_cast
  linarith only [hj,h.lad.mono (show 6 ≤ 222 by decide)]

lemma inv_eps : Major (exp (-level A U 230))⁻¹ (100*level A U 242) := by
  rw [← exp_neg,neg_neg]
  exact (Major.exp_self _).mono (by
    linarith only [h.lad.mono (show 230 ≤ 242 by decide),h.lad.pos 242])

end Plan

end LogRank.ScalePass
