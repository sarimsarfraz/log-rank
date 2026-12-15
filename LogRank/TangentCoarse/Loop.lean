module
public import LogRank.TangentCoarse.Prices

/-!
# Simultaneous thresholds for every residual trial
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open Filter TangentOptimize
variable {t : Tools} {p : Plan t} {m : ℕ}

lemma high_degree (t : Tools) (a : ℝ) (ha : 0 ≤ a) :
    ∀ᶠ p in high t, a ≤ (p.m₀:ℝ) :=
  (high_first t a ha).mono fun p hh => by
    linarith only [hh,log_le_sub_one_of_pos (zero_lt_one.trans_le p.m1)]

lemma high_beta (t : Tools) : ∀ᶠ p in high t, p.β ≤ 1/1000 := by
  filter_upwards [high_degree t 1000 (by norm_num)] with p hp
  have h := (p.degree_bound (k := 1) (by simpa using p.ratio_one))
  simp only [Plan.degree,one_pow,pow_one] at h
  rw [Plan.β,← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    ((hp.trans h).trans (le_self_pow₀ p.cap_one (by decide)))

lemma high_reg (t : Tools) {c : ℝ} (hc : 1 ≤ c) :
    ∀ᶠ p in high t, (2 + log 3 + log (2*(c*p.D)) + 1/p.σ)^t.G ≤ log p.K := by
  have hd := ((Factor.cnst (trialBase t) (by norm_num : (1:ℝ) ≤ 2)).mul
    ((Factor.cnst _ hc).mul Factor.dim.big)).cost
  have hi := Poly.cnst (trialBase t)
    (show 0 ≤ 2+log 3 by linarith only [log_nonneg (by norm_num : (1:ℝ) ≤ 3)])
  exact (((hi.add hd).add Poly.sigma).pow t.G).second

lemma regSize_mono (p : Plan t) {Q Q' : ℝ} (hQ : 0 ≤ Q) (hle : Q ≤ Q') :
    regSize p.D Q p.σ ^ t.G ≤ regSize p.D Q' p.σ ^ t.G := by
  have hn := p.hσ
  have hd := p.d1
  have h₁ : 1 ≤ 2+(Q+2) := by linarith
  have h₂ : 1 ≤ 2*((Q+1)*p.D) :=
    one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_mul_of_one_le_of_one_le (by linarith) hd)
  have he : 0 ≤ regSize p.D Q p.σ := by
    unfold regSize
    linarith only [log_nonneg h₁,log_nonneg h₂,one_div_pos.mpr hn]
  refine pow_le_pow_left₀ he ?_ _
  exact add_le_add (add_le_add (add_le_add le_rfl
    (log_le_log (zero_lt_one.trans_le h₁) (by linarith)))
    (log_le_log (zero_lt_one.trans_le h₂) (by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (add_le_add hle le_rfl) p.d0.le) (by norm_num)))) le_rfl

lemma high_loop (t : Tools) :
    ∀ᶠ p in high t, ∀ m : ℕ, p.m₀ ≤ m → (m:ℝ) ≤ p.cap →
      (∀ j, p.price m j ≤ p.cap) → p.Loop m := by
  have hcost := ((Factor.cnst (trialBase t) (by norm_num : (1:ℝ) ≤ 32)).mul Factor.rounds).tiny
  filter_upwards [high_slack t,high_degree t 3 (by norm_num),high_reg t (c := 1) le_rfl,
    (Factor.power_size.pow t.G).second,Factor.maxCopies.tiny,
    (Factor.inverse_threshold.pow t.H).first,(Factor.inverse_size.pow t.H).second,
    hcost] with p hs hd hr hp hQ hl hu hc
  intro m hm hm' ht
  have hm₁ := p.hm.trans hm
  have hm₂ : (p.m₀:ℝ) ≤ m := by exact_mod_cast hm
  have hh := p.max_copies hm₁ hm'
  refine ⟨hs,hm₁,by simpa only [one_mul] using hr,?_,?_,?_,?_,p.ticket (hd.trans hm₂),ht,hc⟩
  · exact (regSize_mono p (Nat.cast_nonneg _) hh).trans hp
  · exact (mul_le_mul_of_nonneg_right hh hs.lpos.le).trans hQ
  · exact hl.trans (log_le_log (zero_lt_one.trans_le p.m1) (hm₂.trans (copies_ge_m hm₁)))
  · have hn : 1 ≤ (copiesAt m:ℝ) := by exact_mod_cast copies_ge hm₁
    have hl' := log_le_log (zero_lt_one.trans_le hn)
      ((copies_le_sq hm₁).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hm' _))
    refine (pow_le_pow_left₀ ?_ (add_le_add le_rfl hl') t.H).trans hu
    exact add_nonneg (zero_le_one.trans p.ratio_one) (log_nonneg hn)

lemma high_marginal (t : Tools) :
    ∀ᶠ p in high t, ∀ m : ℕ, 1 ≤ m → (∀ j, p.price m j ≤ p.cap) →
      ∀ j, 3*tiny p.K p.σ*p.price m j^12 ≤ p.marg := by
  have hh := ((((Factor.cnst (trialBase t) (by norm_num : (1:ℝ) ≤ 3)).mul
    (Factor.cap.pow 12)).mul Factor.coefficient.big).mul (Factor.inverse_score.big.pow 2)).tiny
  filter_upwards [hh,Factor.coefficient.ge,high_slack t] with p ht hC hs
  intro m hm hp j
  have hs' := p.score_pos
  have hc := zero_lt_one.trans_le hC
  change _ ≤ p.s^2/p.coefficient
  rw [le_div_iff₀ hc]
  have hn := hs.lpos
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (p.price_ge hm j)) (hp j) 12)
      (by positivity : 0 ≤ 3*tiny p.K p.σ)) hc.le).trans ?_
  rw [inv_pow,mul_right_comm _ (_⁻¹),← div_eq_mul_inv,div_le_one (by positivity)] at ht
  linarith only [ht]

lemma high_room (t : Tools) :
    ∀ᶠ p in high t, p.cap^3 ≤ p.K^(0.0005:ℝ) := by
  filter_upwards [(Factor.cap.pow 3).tiny,high_slack t] with p hh hs
  have ht := hs.pay hh (by linarith only [hs.le] : (0:ℝ)+p.σ ≤ 0.0005)
  simpa only [rpow_zero,mul_one] using ht

lemma high_levels (t : Tools) : ∀ᶠ p in high t, ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ ratio p.D →
    p.Level (p.degree k) := by
  filter_upwards [high_loop t,high_beta t,(Factor.opt.pow t.N).second,
    high_marginal t,high_room t] with p hq hβ ho hm hr
  intro k hk hk'
  have hp := p.price_budget hk hk'
  have h := p.degree_ge hk
  have hi := p.hm.trans h
  refine ⟨hq _ h (p.degree_bound hk') hp,hβ.trans (by norm_num),ho,p.coeff_budget hk',
    hm _ hi hp,fun j => ?_⟩
  exact (pow_le_pow_left₀ (zero_le_one.trans (p.price_ge hi j)) (hp j) 3).trans hr

end LogRank.TangentCoarse

