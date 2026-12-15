module

public import LogRank.ScaleSample.Tolerance

/-!
# Fitting the chosen transfer parameters into the common bound
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace TransferSize

variable {D R e ξ τ m K c : ℝ} {q n S : ℕ}

namespace Sizes

lemma tol_cap (h : Sizes D R e ξ τ m) : log (1/tolerance D R e ξ τ) ≤ cap m := by
  have hr := h.rp
  have ht := h.signal
  have hm : 1 ≤ m := by linarith only [h.base]
  have hl : log (1/τ) ≤ m := h.log_signal
  rw [one_div,log_inv] at hl
  have hh := mul_le_of_le_one_left h.log_ratio h.expo_le
  rw [one_div,log_inv,tolerance,log_mul (by positivity) (exp_pos _).ne',
    log_mul ht.ne' (by positivity),log_rpow (by positivity),← inv_div,log_inv,log_exp]
  unfold cap cost
  linarith only [hl,hh,h.ratio,h.penalty_ub,le_self_pow₀ hm (by decide : 3 ≠ 0),hm]

lemma rate_inv (h : Sizes D R e ξ τ m) :
    rate (bits ξ) D (e/8) ≤ 1/precision (rate (bits ξ) D (e/8)) := by
  rw [one_div,precision,exp_neg,inv_inv]
  refine le_trans ?_ (add_one_le_exp _)
  linarith only [h.rate_nn]

lemma regime (h : Sizes D R e ξ τ m) (hk : 2 ≤ K) (hq : (q:ℝ) ≤ m)
    (hw : Window n K e m c S) :
    Regime K D R e τ (step ξ) (tolerance D R e ξ τ) S (layers R ξ τ) (bits ξ) q n := by
  have ht := h.signal
  have hs := step_pos ξ
  have hd := h.tol_pos
  have hu : 1/tolerance D R e ξ τ ≤ S := hw.pay _ (by positivity) h.tol_cap
  have hp := (one_div_le_one_div_of_le hd h.tol_bound.1).trans hu
  exact {
    big := hw.big
    size := hk
    dim := h.dim
    op := h.op
    prob := h.prob
    prob_le := h.prob_le
    signal := ht
    signal_le := h.signal_le
    slack := step_gap h.expo
    power := step_power h.expo
    tol := hd
    tol_le := h.tol_bound.2
    factor := hq.trans hw.base
    dim_le := (show D ≤ m by linarith only [h.dim_le]).trans hw.base
    op_le := hw.pay _ h.rp (h.log_R.trans (cap_self h.base))
    log_le := hw.log_le
    slack_le := hw.pay _ hs h.step_cap.1
    layers := h.layers_le.trans hw.base
    last := hw.pay _ (by positivity) h.step_cap.2
    signal_inv := hw.pay _ (by positivity) (h.log_signal.trans (cap_self h.base))
    tol_inv := hu
    rate_le := h.rate_inv.trans hp
    precision_inv := hp
    margin := h.margin
    growth := hw.growth }

end Sizes

lemma tolerance_eq (D R e ξ τ : ℝ) :
    τ * (τ/R)^ξ * exp (-cost*(D+1)*(1+1/ξ)/e) = tolerance D R e ξ τ := by
  unfold tolerance penalty
  ring_nf

lemma tolerance_zero (D R e τ : ℝ) :
    τ * exp (-cost*(D+1)/e) = tolerance D R e 0 τ := by
  rw [← tolerance_eq]
  simp

end TransferSize
end LogRank.ScaleTransfer.Coord
