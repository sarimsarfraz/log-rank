module
public import LogRank.TangentCoarse.TransportError

/-!
# One exponent for all future tangent precisions
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open Filter TangentOptimize
variable {t : Tools} {p : Plan t} {n H : ℕ} {m ε : ℝ}
namespace Plan

def fixedCost (p : Plan t) :=
  2+5*p.D+1/rate + log p.T + log (1/p.β) + log (2+log p.K) + 1/(p.σ/10^5)

def trialLoad (p : Plan t) (m ε : ℝ) :=
  TangentQuantum.size p.K (5*p.D) rate m p.T (p.β*ε) + 1/(p.σ/10^5)

def calibratedTrial (p : Plan t) (H : ℕ) : Prop :=
  ∀ m ε : ℝ, p.m₀ ≤ m → m ≤ p.cap → 0 < ε → ε ≤ 1 →
    let S := work p.K p.D p.δ p.σ m ε ^ H
    exp (-S) ≤ p.β*ε ∧ p.trialLoad m ε ^ t.L ≤ S

lemma load_eq (p : Plan t) (hm : 0 < m) (he : 0 < ε) :
    p.trialLoad m ε = p.fixedCost + log m + log (2/ε) := by
  have ht := zero_lt_one.trans_le p.T_ge
  have hβ := p.β_pos
  unfold trialLoad TangentQuantum.size fixedCost
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) ht.ne',
    log_mul (by norm_num) hm.ne',log_mul hβ.ne' he.ne',one_div p.β,log_inv,
    log_div (by norm_num) he.ne']
  ring

lemma load_precision (p : Plan t) (hm : 1 ≤ m) (he : 0 < ε) :
    -log (p.β*ε) ≤ p.trialLoad m ε := by
  rw [p.load_eq (zero_lt_one.trans_le hm) he,fixedCost,log_mul p.β_pos.ne' he.ne',
    log_div (by norm_num) he.ne',one_div p.β,log_inv]
  have hs := p.hσ
  linarith only [p.hd,log_nonneg p.T_ge,p.loglog_nn,log_nonneg hm,
    log_nonneg (by norm_num : (1:ℝ) ≤ 2),show 0 ≤ 1/(p.σ/10^5) by positivity,
    show 0 ≤ 1/rate by norm_num [rate]]

lemma extra_nn (he : 0 < ε) (he' : ε ≤ 1) : 0 ≤ log (2/ε) :=
  log_nonneg ((le_div_iff₀ he).mpr (by linarith))

lemma full_work (hm : p.m₀ ≤ m) (he : 0 < ε) (he' : ε ≤ 1) :
    p.total ≤ work p.K p.D p.δ p.σ m ε := by
  have hl := log_le_log (zero_lt_one.trans_le p.m1) hm
  unfold total small work
  linarith only [hl,extra_nn he he']

lemma load_bound (h : p.fixedCost ≤ p.total^n) (hn : 0 ≤ p.fixedCost)
    (hm : p.m₀ ≤ m) (he : 0 < ε) (he' : ε ≤ 1) :
    0 ≤ p.trialLoad m ε ∧ p.trialLoad m ε ≤ work p.K p.D p.δ p.σ m ε ^ (n+2) := by
  let w := work p.K p.D p.δ p.σ m ε
  have hm' := p.m1.trans hm
  have hw : p.total ≤ w := full_work hm he he'
  have hw₂ := p.total_two.trans hw
  have hw₁ := p.total_one.trans hw
  have h₁ : p.fixedCost ≤ w^(n+1) :=
    h.trans ((pow_le_pow_left₀ (zero_le_one.trans p.total_one) hw _).trans
      (pow_le_pow_right₀ hw₁ (Nat.le_succ n)))
  have h₂ : log m + log (2/ε) ≤ w^(n+1) := by
    refine le_trans ?_ (le_self_pow₀ hw₁ (Nat.succ_ne_zero n))
    have hs := p.hσ
    have hh := p.small_two
    unfold w work
    unfold small at hh
    linarith only [hh,one_div_pos.mpr hs]
  rw [p.load_eq (zero_lt_one.trans_le hm') he]
  refine ⟨by linarith only [hn,log_nonneg hm',extra_nn he he'],?_⟩
  change _ ≤ w^(n+2)
  rw [pow_succ]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hw₂
    (pow_nonneg (zero_le_one.trans hw₁) (n+1))]

lemma calibrated_of_load (h : p.fixedCost ≤ p.total^n) (hn : 0 ≤ p.fixedCost)
    (hH : (n+2)*(t.L+1) ≤ H) : p.calibratedTrial H := by
  intro m ε hm _ he he'
  have hw := p.total_one.trans (full_work hm he he')
  obtain ⟨hl,hu⟩ := load_bound h hn hm he he'
  have h₁ : n+2 ≤ H := (Nat.le_mul_of_pos_right (n+2) (Nat.succ_pos t.L)).trans hH
  have h₂ : (n+2)*t.L ≤ H := (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans hH
  constructor
  · rw [← log_le_log_iff (exp_pos _) (mul_pos p.β_pos he),log_exp,neg_le]
    exact (p.load_precision (p.m1.trans hm) he).trans
      (hu.trans (pow_le_pow_right₀ hw h₁))
  · refine (pow_le_pow_left₀ hl hu _).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ hw h₂

end Plan

namespace Poly

lemma fixedCost : Poly (trialBase t) (fun p => p.fixedCost) := by
  have h₁ := cnst (trialBase t) (by norm_num : (0:ℝ) ≤ 2)
  have h₂ := (cnst (trialBase t) (by norm_num : (0:ℝ) ≤ 5)).mul dim.small.big
  have h₃ := cnst (trialBase t) (by norm_num [rate] : 0 ≤ 1/rate)
  have h₄ : Poly (trialBase t) (fun p => 1/(p.σ/10^5)) := by
    refine ((cnst _ (by norm_num : (0:ℝ) ≤ 10^5)).mul sigma).agree ?_
    exact Eventually.of_forall fun p => by rw [one_div,one_div,inv_div,div_eq_mul_inv]
  exact (((((h₁.add h₂).add h₃).add Factor.T.cost).add
    Factor.one_beta.cost).add loglog.big).add h₄

end Poly

lemma high_quantum (t : Tools) :
    ∃ n : ℕ, ∀ᶠ p in high t, ∀ H : ℕ, n ≤ H → p.calibratedTrial H := by
  obtain ⟨n,hn⟩ := (Poly.fixedCost (t := t)).bound
  refine ⟨(n+2)*(t.L+1),?_⟩
  filter_upwards [hn,Poly.fixedCost.nn] with p hh hp
  exact fun H => Plan.calibrated_of_load hh hp

end LogRank.TangentCoarse

