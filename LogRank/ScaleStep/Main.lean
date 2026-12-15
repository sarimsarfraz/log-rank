module
public import LogRank.ScaleStep.Check

/-! One dimension step satisfies all scalar requirements of the model proof. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleStep
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleNumbers

variable {b : Step} {s : Stage} {G X V F H U R B P S d e t z a x y u v : ℝ}
  {n m p q : ℕ}

/-- With the given initial and final tiers there is one common choice of
parameters for both fits, both compressions and the residual comparison. -/
theorem Frame.numeric (h : Frame b G X V F H) (g : Next b G X V) :
    NumericStep replacementCheck b h.work := by
  have hp := (Scaled.up (zero_le_one.trans b.start.hP)
    (show 0 ≤ 50*G by linarith only [h.gpos])).trans g.coeff
  have hw := (Scaled.up (zero_le_one.trans b.start.hW)
    (show 0 ≤ 30*X by linarith only [h.xpos])).trans g.width
  have hs := h.slope.le.trans ((exp_le_exp.mpr
    (show V ≤ V*(1+3/b.n)+100*X by
      have hh := le_mul_of_one_le_right h.vnn (show (1:ℝ) ≤ 1+3/b.n from
        le_add_of_nonneg_right (by positivity))
      linarith only [hh,h.xpos])).trans g.slope)
  exact ⟨h.tau,h.tau_le,h.omega_pos,h.omega_le,zero_le_one.trans h.d₀,zero_le_one.trans h.e₀,
    h.P₀,h.S₀,h.corrects,h.first_compression,h.dim₁,h.high₁,h.cap₁,h.P₁,h.S₁,rfl,
    h.fit_cost,h.replacement,h.S₂,h.dim₂,h.high₂,h.cap₂,h.slope₂,h.mix,h.mix_dim,
    h.mix_high,h.mix_cap,h.mix_slope,h.second_compression g,h.dim g,h.high g,h.cap g,
    g.value,hp,hs,hw,h.word_loss,h.cost,h.future,h.robust⟩

theorem step (h : Frame b G X V F H) (g : Next b G X V) :
    ∃ w, NumericStep replacementCheck b w := ⟨h.work,h.numeric g⟩

end LogRank.ScaleStep
