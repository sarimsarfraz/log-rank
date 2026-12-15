module
public import LogRank.PowersBlocks.Experiment

/-!
# Paying for the first measurement

When U is large compared with m d log(2m), the binary test already
gives the full conclusion. In the other regime even the logarithm
of the number of spectral intervals is affordable. This avoids a
preliminary absolute-deviation estimate for the whole spectrum.
-/
@[expose] public section
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

namespace Scale

variable (h : Scale m U d)

include h

lemma log_cost : log (2*(m:ℝ)) ≤ d^2*log (2*(m:ℝ)) :=
  le_mul_of_one_le_left (by linarith only [h.log_degree]) (one_le_pow₀ h.ratio)

lemma d_cost : d ≤ 2*(d^2*log (2*(m:ℝ))) := by
  linarith only [mul_le_mul_of_nonneg_left h.cost h.dpos.le]

lemma U_cost (hU : U ≤ 128*m*d*log (2*(m:ℝ))) :
    log U ≤ 260*(d^2*log (2*(m:ℝ))) := by
  have hℓ : 0 < log (2*(m:ℝ)) := by linarith only [h.log_degree]
  have hd := h.dpos
  have hm := h.mpos
  have he := log_le_log h.pos hU
  rw [log_mul (by positivity) hℓ.ne',log_mul (by positivity) hd.ne',
    log_mul (by norm_num) hm.ne'] at he
  have h₁ := log_le_log hm (show (m:ℝ) ≤ 2*m by linarith only [hm])
  linarith only [he,h₁,h.d_cost,h.log_cost,h.ratio,log_le_sub_one_of_pos hd,
    log_le_sub_one_of_pos hℓ,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<128)]

omit [DecidableEq ι] in
lemma bins (hU : U ≤ 128*m*d*log (2*(m:ℝ))) (hr : 0 < Fintype.card ι)
    (hb : log (Fintype.card ι:ℝ) ≤ d*U) (hn : n ≤ m) :
    log (Fintype.card (Second.Bin (Fin n → ι)):ℝ) ≤ 270*d^2*log (2*(m:ℝ)) := by
  have hm := h.mpos
  have hd := h.dpos
  have hu := h.pos
  have hr' : 1 ≤ (Fintype.card ι:ℝ) := Nat.one_le_cast.mpr hr
  have he : (Fintype.card (Second.Bin (Fin n → ι)):ℝ) ≤ 2*m*d*U := by
    rw [Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,Nat.cast_succ,Nat.cast_pow,log_pow]
    have hh := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg n) (log_nonneg hr'))
    have hh' := mul_le_mul (Nat.cast_le.mpr hn) hb (log_nonneg hr') hm.le
    have he := mul_le_mul (one_le_mul_of_one_le_of_one_le h.mone h.ratio) h.large
      (by norm_num) (mul_nonneg hm.le hd.le)
    linarith only [hh,hh',he]
  have hp : 0 < Fintype.card (Second.Bin (Fin n → ι)) := by rw [Fintype.card_fin]; omega
  refine (log_le_log (Nat.cast_pos.mpr hp) he).trans ?_
  rw [log_mul (by positivity) hu.ne',log_mul (by positivity) hd.ne']
  linarith only [h.U_cost hU,h.d_cost,h.log_cost,h.ratio,log_le_sub_one_of_pos hd]

end Scale
end LogRank.PowersBlocks
