module
public import LogRank.ScalePrice.Growth

/-! Uniform likelihood and list-size budgets from the logarithmic threshold. -/
@[expose] public section
noncomputable section
namespace LogRank.ScalePrice
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleTransfer ScaleCuts ScaleAssemble

variable {K D R p q ξ τ c A C α B a d κ Q : ℝ} {L Lp Lr Lt : ℕ}

lemma base_positive : 0 < base := by norm_num [base]

lemma gauge_room (h : Room K a B) (hq : 0 ≤ q) (hq' : q ≤ B) (hc : 11*a ≤ c*base) :
    log (q+1) + K^(10*a) ≤ K^(c*base) := by
  have hk : 0 < K := by linarith [h.two]
  have ha : 2 ≤ K^a := by
    linarith only [h.four,h.ge (show a/64 ≤ a by linarith [h.pos])]
  have hm : log (q+1) ≤ K^(10*a) := by
    have hs := h.ge (show a/64 ≤ 10*a by linarith [h.pos])
    linarith only [log_le_sub_one_of_pos (by linarith : 0 < q+1),h.four,hq',hs]
  calc
    _ ≤ 2*K^(10*a) := by linarith only [hm]
    _ ≤ K^a*K^(10*a) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ ≤ _ := by
      rw [← rpow_add hk]
      exact rpow_le_rpow_of_exponent_le (by linarith [h.two]) (by linarith only [hc])

lemma compose_room (h : Room K a B) (ha : a ≤ base/100) :
    K^(base/3) + (K^(base/3)+4) + K^(base/8) ≤ K^(base/2) := by
  have hk : 0 < K := by linarith [h.two]
  have hb := base_positive
  have hi : 4 ≤ K^(base/6) := by
    linarith only [h.four,h.ge (show a/64 ≤ base/6 by linarith)]
  have hj : 4 ≤ K^(base/3) := hi.trans (rpow_le_rpow_of_exponent_le
    (by linarith [h.two]) (by linarith))
  have hu := rpow_le_rpow_of_exponent_le (by linarith [h.two] : 1 ≤ K)
    (show base/8 ≤ base/3 by linarith)
  have he : K^(base/2) = K^(base/3)*K^(base/6) := by
    rw [← rpow_add hk,show base/3+base/6 = base/2 by ring]
  rw [he]
  linarith only [hj,hu,mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ K^(base/3))]

lemma condition_room (h : Room K a B) (ha : a ≤ base/100)
    (hq : 0 ≤ q) (hq' : q ≤ B) (ht : 0 < τ) (hQ : 0 < Q)
    (hl : log (2*Q/(τ/2)) ≤ B) :
    Q * (exp (-(K^(base/3))) + q * exp (-(K^(base/2)))) ≤ τ/4 := by
  have hb := base_positive
  have hk : 0 < K := by linarith [h.two]
  have hu := rpow_le_rpow_of_exponent_le (by linarith [h.two] : 1 ≤ K)
    (show base/3 ≤ base/2 by linarith)
  have he : exp (-(K^(base/2))) ≤ exp (-(K^(base/3))) := exp_le_exp.mpr (neg_le_neg hu)
  have hc : 2*Q/(τ/2) * (q+1) ≤ exp (K^(base/3)) := by
    rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity)]
    linarith only [hl,hq',h.four,log_le_sub_one_of_pos (by linarith : 0 < q+1),
      h.ge (show a/64 ≤ base/3 by linarith)]
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hq))
    hQ.le).trans
  rw [exp_neg,← one_add_mul,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  have heq : Q * (1+q) = τ/4 * (2*Q/(τ/2)*(q+1)) := by field_simp; ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

end LogRank.ScalePrice
