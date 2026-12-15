module
public import LogRank.TangentCoarse.Loop

/-!
# Terminal and fixed-map error allowances
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open Filter TangentOptimize
variable {t : Tools} {p : Plan t}

lemma high_terminal (t : Tools) : ∀ᶠ p in high t, p.TerminalChecks := by
  have h₁ := ((Factor.dim (t := t)).big.mul Factor.logK.big).tiny
  have h₂ := (((Factor.cnst (seedBase t) (by norm_num : (1:ℝ) ≤ 10)).mul
    Factor.dim).mul Factor.logK).fit (by norm_num : (0:ℝ) < 0.02)
  filter_upwards [high_slack t,high_first t 1000 (by norm_num),h₁,h₂] with p hs hl hd hw
  exact ⟨hs,hl,by rwa [mul_comm],hw⟩

lemma high_scale (t : Tools) :
    ∀ᶠ p in high t, tiny p.K p.σ ≤ lowerScale p.K p.D p.δ ^ 2 := by
  filter_upwards [(Factor.inv_lower.big.pow 2).tiny] with p hh
  have he := lowerScale_pos p.hk p.hd p.hδ
  rw [inv_pow,mul_comm,← div_eq_mul_inv,div_le_one (by positivity)] at hh
  exact hh

lemma Plan.correction (p : Plan t) : p.G₀ * (2*√(8*p.s)) ≤ 0.001 := by
  have hg := zero_lt_one.trans_le p.g_one
  have hs := p.score_pos
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,mul_pow,sq_sqrt (by positivity)]
  rw [Plan.s]
  have hh : p.G₀^2 ≤ p.G₀^4 := pow_le_pow_right₀ p.g_one (by decide)
  rw [show p.G₀^2 * ((2:ℝ)^2 * (8 * ((10^6*p.G₀)^4)⁻¹)) =
      (32*p.G₀^2)/(10^6*p.G₀)^4 by ring,div_le_iff₀ (by positivity)]
  linarith only [hh,pow_nonneg hg.le 4]

lemma high_mismatch (t : Tools) :
    ∀ᶠ p in high t, p.G₀*p.mismatch + p.β ≤ 0.01 := by
  have h := ((Factor.cnst (trialBase t) (by norm_num : (1:ℝ) ≤ 1000)).mul
    Factor.growth.big).tiny
  filter_upwards [h,high_beta t] with p hh hβ
  rw [Plan.mismatch,mul_add]
  linarith only [hh,p.correction,hβ]

lemma raw_linear (p : Plan t) {m : ℝ} (hm : 1 ≤ m) (hm' : m ≤ p.cap) :
    raw p.b m ≤ 1000*p.b^2*p.cap := by
  have h : m^(0.775:ℝ) ≤ m := by
    exact (rpow_le_rpow_of_exponent_le hm (by norm_num : (0.775:ℝ) ≤ 1)).trans_eq
      (rpow_one _)
  exact mul_le_mul_of_nonneg_left (h.trans hm') (by positivity)

lemma high_raw (t : Tools) : ∀ᶠ p in high t, ∀ m : ℝ, 1 ≤ m → m ≤ p.cap →
    p.top*(raw p.b m*tiny p.K p.σ^18) ≤ p.charge := by
  have hf := ((Factor.cnst (trialBase t) (by norm_num : (1:ℝ) ≤ 1000)).mul
    (Factor.plan_b.big.pow 2)).mul Factor.cap
  have hh := ((Factor.top.big.mul hf).mul Factor.inv_charge.big).tiny
  filter_upwards [hh,high_slack t] with p h hs
  intro m hm hm'
  have ht := p.charge_pos
  rw [mul_right_comm _ p.charge⁻¹,← div_eq_mul_inv,div_le_one ht,mul_assoc] at h
  have hr : 0 ≤ 1000*p.b^2*p.cap := by have hp := p.cap_pos; positivity
  rw [← mul_assoc] at h
  refine le_trans ?_ h
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (raw_linear p hm hm') (pow_le_of_le_one hs.lpos.le hs.lone (by decide))
      (pow_nonneg hs.lpos.le _) hr) (zero_le_one.trans p.top_one)

end LogRank.TangentCoarse

