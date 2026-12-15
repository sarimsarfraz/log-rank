module
public import LogRank.ScaleStep.Fresh

/-! All precision, list and covariance inequalities for the residual comparison. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleStep
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleNumbers

variable {b : Step} {s : Stage} {G X V F H U R B P S d e t z a x y u v : ℝ}
  {n m p q : ℕ}

theorem Frame.replacement (h : Frame b G X V F H) :
    replacementCheck (b.replacement h.work) := by
  refine ⟨exp (G/20), exp F, signal G, retained G, discard G F, additive G F,?_⟩
  have hs := h.reserves
  have hr : b.s.α ≤ finalRate := by linarith only [alpha_final b.s,b.s.hα]
  have hx : H ≤ 100*H := by linarith only [hs.large]
  have ht := (Major.exp_self F).mono h.fh
  have ht' := ht.mono hx
  have hn : 1 ≤ exp F := by linarith only [h.raw_bound]
  have hp := b.start.hP.trans h.P₁
  have hu := b.start.hS.trans h.S₁
  have hε : 0 < additive G F := exp_pos _
  have hi := h.inv_additive.mono hx
  have hκ : 0 < discard G F := exp_pos _
  have h₁ := zero_lt_one.trans_le (t_bound b)
  have h₂ := zero_le_one.trans (e_bound b)
  have hc := hs.cut_size (Nat.cast_nonneg _) (Nat.cast_nonneg _) h.sg h.sg h.raw_bound
    (exp_pos (-(G/2))) h.signal_unit ht' ((major_inv_exp_neg (G/2)).mono
      (by linarith only [hs.large,h.gh]))
  have hd := hs.small_pair h₁ h₂ h.high_dim ht hκ h.inv_discard hε.le h.minor'
  have he := hs.small_product h.many h₁ h₂ h.high_dim h.low_saving ht hκ h.inv_discard
    hε.le (Frame.minor (G := G) (F := F))
  exact ⟨m_one b,m_le b,h.d₁,h.e₁,e_bound b,z_bound b,l_bound b,l_le_t b,
    spread b,h.high_dim,first_value b,le_rfl,hp,hu,h.omega_pos,h.omega_le,
    by exact div_pos b.heta (by norm_num),by change b.η/3 ≤ 1; linarith only [b.heta'],
    h.gap,h.gap_le,h.rate,h.rate_le,h.units.le,h.active_raw,h.active_dim,rfl,
    h.response_width h.d₁,h.many_low,h.many_high,h.high_cap (zero_le_one.trans hp),
    h.response_slope (zero_le_one.trans hu),exp_pos _,h.good_signal,exp_pos _,h.weak_signal,
    h.precision,h.fit_signal,hκ,h.small,hε,h.small_additive,h.main_reg,h.fresh,
    h.gap_log,hs.for_rate hr,h.spare,h.shift,h.center,hs.cover hn ht',hs.lists h.ph h.mh,
    hc,h.event_cost,h.late_robust,hs.relative hr hn hε h.small_additive ht' hi,
    hs.multi hr h.mh hε h.small_additive hi,hd,he⟩

end LogRank.ScaleStep
