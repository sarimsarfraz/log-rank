module
public import LogRank.TangentFactor.Main

/-! Synchronization of the two arity thresholds. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity
open Entropy PowersEntropy SongZhang SongZhang.Gram Real Finset

variable {B H H' A A' : ℕ}

theorem Inverse.weaken (h : Inverse B H A) (hh : H ≤ H') (ha : A ≤ A') :
    Inverse B H' A' := by
  intro X U _ _ _ μ a K D e m hk hd he he' hm hK hmin hmax hiso hs hg
  have h₀ : 1 ≤ 2+D/e := by
    have hr : 0 ≤ D/e := div_nonneg (zero_le_one.trans hd) he.le
    linarith only [hr]
  have h₁ : 1 ≤ 2+D/e+log (2+log K) :=
    h₀.trans (le_add_of_nonneg_right (log_nonneg
      (by linarith only [log_nonneg (by linarith only [hk] : 1 ≤ K)])))
  have h₂ : 1 ≤ 2+D/e+log (m:ℝ) :=
    h₀.trans (le_add_of_nonneg_right (log_natCast_nonneg _))
  have hm' : (1:ℝ) ≤ m := (one_le_pow₀ h₁).trans (hm.trans (log_le_self (by positivity)))
  obtain ⟨q,W,f,F,hq,hq',hw,hf,hu,hhit⟩ := h a hk hd he he'
    ((pow_le_pow_right₀ h₁ hh).trans hm) ((pow_le_pow_right₀ h₂ hh).trans hK)
    hmin hmax hiso hs hg
  refine ⟨q,W,f,F,hq,hq',hw,hf,hu,hhit.trans ?_⟩
  apply μ.prob_mono
  intro x hx
  obtain ⟨b,hb,ht⟩ := hx
  exact ⟨b,hb,(one_div_le_one_div_of_le
    (pow_pos (zero_lt_one.trans_le hm') _)
    (pow_le_pow_right₀ hm' (Nat.pow_le_pow_right (by omega) ha))).trans ht⟩

theorem pair_of_inverse (hb : 1 ≤ B) (hh : 1 ≤ H) (ha : 1 ≤ A) (h : Inverse B H A) :
    ∃ B H A : ℕ, 1 ≤ B ∧ 1 ≤ H ∧ 1 ≤ A ∧ Inverse B H A ∧ SmallInverse B H A := by
  obtain ⟨H',A',hh',ha',hs⟩ := small_of_inverse hb hh ha h
  exact ⟨B,H',A',hb,hh.trans hh',ha.trans ha',h.weaken hh' ha',hs⟩

end LogRank.TangentArity
