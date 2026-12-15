module
public import LogRank.ScaleNumbers.Cross

/-! Log-likelihood budgets for the elementary changes of law and restriction events. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleNumbers
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts

variable {K D B U V L P S R W M C ξ θ δ ε N r t z d e c b a u v x y : ℝ} {p q m n : ℕ}
variable {s : Stage} {H : ℝ}

lemma join (hk : 1 ≤ K) (hr : 1 ≤ log K*(a-r)) (hx : x ≤ K^r) (hy : y ≤ K^r) :
    x+y ≤ K^a := by
  have hk' := zero_lt_one.trans_le hk
  have hc := Major.scale hk' r
  exact (add_le_add hx hy).trans ((hc.add_same hc).le_pow hk' (by linarith only [hr]))

lemma power_up (s : Stage) (hab : a ≤ b) : s.K^a ≤ s.K^b :=
  rpow_le_rpow_of_exponent_le s.hk' hab

namespace Reserves
variable (h : Reserves s H)
include h

lemma join (hr : s.α ≤ a-r) (hx : x ≤ s.K^r) (hy : y ≤ s.K^r) : x+y ≤ s.K^a :=
  ScaleNumbers.join s.hk' (by linarith only [h.enough hr,h.large]) hx hy

lemma restrict (hx : x ≤ 1000*H) : x+s.K^(base/64) ≤ s.K^(base/32) :=
  h.join (r := base/64) (by linarith only [alpha_rate s,s.hα])
    (hx.trans ((by linarith only [h.large] : 1000*H ≤ 1000000*H).trans
      (h.many (by linarith only [alpha_rate s,s.hα])))) le_rfl

lemma reg_cost :
    log 2+s.K^(5*base)+s.K^(2*base) ≤ s.K^(10*base-3*base) := by
  have hu := alpha_rate s
  have hp := s.hα
  refine h.join (r := 6*base) (by linarith) ?_ (power_up s (by linarith))
  exact h.join (r := 5*base) (by linarith)
    ((Major.two.log_le zero_lt_two).trans (one_le_rpow s.hk' (by linarith))) le_rfl

lemma below_base : s.K^(base/2)+s.K^(base/32) ≤ s.K^base := by
  have hu := alpha_rate s
  have hp := s.hα
  exact h.join (r := base/2) (by linarith) le_rfl (power_up s (by linarith))

lemma act_cost :
    s.K^(2*base)+(s.K^(base/2)+s.K^(base/32)) ≤ s.K^(4*base) := by
  have hu := alpha_rate s
  have hp := s.hα
  exact h.join (r := 2*base) (by linarith) le_rfl (h.below_base.trans (power_up s (by linarith)))

lemma correction_cost :
    s.K^(11*base)+(log 2+s.K^(5*base)) ≤ s.K^(12*base) := by
  have hu := alpha_rate s
  have hp := s.hα
  refine h.join (r := 11*base) (by linarith) le_rfl ?_
  exact h.join (r := 5*base) (by linarith)
    ((Major.two.log_le zero_lt_two).trans (one_le_rpow s.hk' (by linarith))) le_rfl

lemma drop (hr : s.α ≤ r) : Major (s.K^(-r)) (-1000000*H) :=
  (Major.scale s.hk0 _).mono (by linarith only [h.enough hr])

end Reserves

end LogRank.ScaleNumbers
