module
public import LogRank.PowersBlocks.Move
public import LogRank.PowersBlocks.Short

/-! The split comparison controls an individual loss of entropy. -/
@[expose] public section
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

namespace Second

variable (e : Ensemble X ι)

lemma score_mean (h : Scale (m+1) U d) (hb : log (Fintype.card ι:ℝ) ≤ d*U)
    (hi : e.Isotropic 4) (hc : e.Cap 100 (10^8)⁻¹ (exp U)) :
    ((meter (jointState e m) U).law (jointState e m)).E score ≤
      60*d*log (2*((m+1:ℕ):ℝ)) := by
  obtain ⟨N,hN,hs,hf⟩ := split_interval e h hb
  obtain ⟨hj,hj'⟩ := outcome_size h.large
  have hw := split_comparison e (experiment e m U) reference hN (exp_pos _) (by norm_num)
    hc (experiment_mean e hi) (h.split_budget hj hj' hs)
  rw [experiment_mass] at hw
  have hr := divide_error hN (hw.trans (add_le_add hf le_rfl))
  refine (recover_score _ h.pos.le).trans ?_
  rw [← Nat.cast_succ] at hr
  have he : ((meter (jointState e m) U).law (jointState e m)).mass =
      (meter (jointState e m) U).mass (jointState e m) := rfl
  rw [he]
  linarith only [hr,h.cost]

theorem step (h : Scale (m+1) U d) (hb : log (Fintype.card ι:ℝ) ≤ d*U)
    (hi : e.Isotropic 4) (hc : e.Cap 100 (10^8)⁻¹ (exp U)) :
    log (Fintype.card ι:ℝ) + e.H m - e.H (m+1) ≤
      3 + log (Fintype.card (Bin (Fin m → ι)):ℝ) + 1920*d^2*log (2*((m+1:ℕ):ℝ)) := by
  have hh := increment (jointState e m) h.large h.ratio e.card_pos hb
  have h₁ : (jointState e m).marginal = e.ρ m := e.forget_copy m
  have h₂ : (jointState e m).H = e.H (m+1) := State.pull_H _ _
  rw [h₁,h₂] at hh
  refine hh.trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left (score_mean e h hb hi hc)
    (show 0 ≤ 32*d by have := h.dpos; positivity)).trans_eq (by ring)

end Second
end LogRank.PowersBlocks
