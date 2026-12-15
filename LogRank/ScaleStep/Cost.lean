module
public import LogRank.ScaleStep.Width

/-! The likelihood and telescoping error budgets for one step. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleStep
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleNumbers

variable {b : Step} {s : Stage} {G X V F H U R B P S d e t z a x y u v : ℝ}
  {n m p q : ℕ}

namespace Frame
variable (h : Frame b G X V F H)
include h

lemma merge {r : ℝ} (hg : b.gap ≤ 4*(a-r)) (hx : x ≤ b.s.K^r) (hy : y ≤ b.s.K^r) :
    x+y ≤ b.s.K^a := by
  apply ScaleNumbers.join b.s.hk' _ hx hy
  have hh := mul_le_mul_of_nonneg_left hg (log_nonneg b.s.hk')
  linarith only [hh,h.gap_cost,h.reserves.large]

lemma low_rate : 12*base ≤ b.rate-10*b.gap := by
  unfold base
  linarith only [h.rate,h.gap_le]

lemma cost :
    b.s.K^(12*base)+b.s.K^(4*base)+b.s.K^(b.rate+b.gap)+
      b.s.K^(b.rate-3*b.gap)+b.s.K^(4*base) ≤ b.s.K^(b.rate+2*b.gap) := by
  have hl := h.low_rate
  have hb := (show 0 < base by norm_num [base])
  have hg := h.gap
  have hh : b.s.K^(12*base)+b.s.K^(4*base) ≤ b.s.K^b.rate :=
    h.merge (r := 12*base) (by linarith) le_rfl (power_up _ (by linarith))
  have hi := h.merge (r := b.rate+b.gap)
    (show b.gap ≤ 4*(b.rate+5*b.gap/4-(b.rate+b.gap)) by linarith)
    (hh.trans (power_up _ (by linarith))) le_rfl
  have hj := h.merge (r := b.rate+5*b.gap/4)
    (show b.gap ≤ 4*(b.rate+3*b.gap/2-(b.rate+5*b.gap/4)) by linarith)
    hi (power_up _ (show b.rate-3*b.gap ≤ b.rate+5*b.gap/4 by linarith))
  exact h.merge (r := b.rate+3*b.gap/2) (by linarith) hj (power_up _ (by linarith))

lemma future : b.s.K^(4*base)+b.s.K^(b.rate-10*b.gap) ≤ b.s.K^(b.rate-6*b.gap) :=
  h.merge (r := b.rate-10*b.gap) (by linarith only [h.gap])
    (power_up _ (by linarith only [h.low_rate,(show 0 < base by norm_num [base])])) le_rfl

lemma robust : b.s.K^(b.rate-3*b.gap)+b.s.K^(b.rate-6*b.gap) ≤ b.s.K^b.rate :=
  h.merge (r := b.rate-3*b.gap) (by linarith only [h.gap])
    le_rfl (power_up _ (by linarith only [h.gap]))

lemma late_robust :
    b.s.K^(b.rate-3*b.gap)+(b.s.K^(base/2)+b.s.K^(base/32)) ≤ b.s.K^b.rate :=
  h.merge (r := b.rate-3*b.gap) (by linarith only [h.gap]) le_rfl
    (h.reserves.below_base.trans (power_up _ (by linarith only
      [h.low_rate,h.gap,(show 0 < base by norm_num [base])])))

lemma word_loss : wordLoss b.m b.B₁*(2*h.work.τ) ≤ b.η/3 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 3)]
  have ht := h.word.mul (Major.two.mul (Major.exp_self (-G)))
  exact (ht.mul (Major.cheap (by norm_num : (0:ℝ) ≤ 3)
    (by norm_num : (3:ℝ) ≤ 3+1))).le_of_inv h.error b.heta (by linarith only [h.large])

end Frame

end LogRank.ScaleStep
