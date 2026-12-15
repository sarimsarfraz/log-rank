module
public import LogRank.ScalePrice.Rates

/-! Common margins for subtraction, regularization and transfer. -/
@[expose] public section
noncomputable section
namespace LogRank.ScalePrice
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleTransfer ScaleCuts ScaleAssemble

variable {K D R p q ξ τ c A C α B a d κ Q : ℝ} {L Lp Lr Lt : ℕ}

lemma rate_pos (hα : 0 < α) : 0 < gaugeRate α := by
  unfold gaugeRate
  positivity

lemma Space.budget (h : Space D p q ξ τ (gaugeRate α) Q B)
    (hroom : Room K (gaugeRate α) B) (hα : 0 < α) (ha : gaugeRate α ≤ base/100)
    (hd : 1 ≤ D) (hq : 4 ≤ Q) (hr : B^Lr ≤ log K) :
    ScaleWeight.Budget K (gaugeRate α) base B D Q (K^α) Lr := by
  have hk : 1 ≤ K := by linarith only [hroom.two]
  refine ⟨hroom,?_,?_,hd,h.dim,hq,h.op,one_le_rpow hk hα.le,?_,?_⟩
  · norm_num [base] at ha
    linarith only [ha]
  · linarith only [ha,base_positive]
  · apply rpow_le_rpow_of_exponent_le hk
    unfold gaugeRate
    linarith only [hα]
  · apply le_trans _ hr
    apply pow_le_pow_left₀ _ h.reg
    exact add_nonneg (add_nonneg (add_nonneg (by norm_num) (log_nonneg (by norm_num)))
      (log_nonneg (by linarith only [hd]))) (one_div_pos.mpr hroom.pos).le

lemma Data.margins (h : Data D R p q ξ τ)
    (hα : 0 < α) (ha : gaugeRate α ≤ base/100) (hc : 11*gaugeRate α ≤ c*base)
    (hA : 0 ≤ A) (hC : sufficient A ≤ C) (hk : 2 ≤ K)
    (hb : factor (gaugeRate α) C * size D R p q ξ τ ^ 2 ≤ B)
    (h16 : B^16 ≤ log K) (hr : B^Lr ≤ log K) (hp : B^Lp ≤ log K) (ht : B^Lt ≤ log K) :
    Margins K D R p q ξ τ α c A B (target D R p q ξ τ C) (tolerance D R p q ξ τ C)
      (enlarged R (tolerance D R p q ξ τ C) q) Lr Lp Lt := by
  have hlarge := sufficient_nonneg hA hC
  have h₀ : 0 ≤ C := by linarith only [hlarge]
  have hh := h.space (rate_pos hα) hlarge hb
  have hroom : Room K (gaugeRate α) B := ⟨hk,rate_pos hα,hh.four,hh.inv,h16⟩
  obtain ⟨h₁,h₂,h₃⟩ := all_costs h.op h.qnn (h.small_pos C) (h.small_le h₀)
  have hQ := h.op.trans h₃
  have hQ' := h.enlarged_pos C
  refine ⟨hh.budget hroom hα ha h.dim hQ hr,h₃,h.tpos,h.tle,h.xpos,h.xle,
    h.positive _,h.small_pos _,h.small_le h₀,h₁,h₂,h.small_first h₀,h.small_loss C,?_,?_,
    gauge_room hroom h.qnn hh.count hc,condition_room hroom ha h.qnn hh.count h.tpos hQ' hh.cond,
    compose_room hroom ha,h.accuracy hA hC⟩
  · exact (pow_le_pow_left₀ (by linarith only [h.dim,h.qnn]) hh.prod _).trans hp
  · apply le_trans _ ht
    apply pow_le_pow_left₀ _ hh.trans
    have hl := log_nonneg (show 1 ≤ 2 * enlarged R (tolerance D R p q ξ τ C) q / (τ/2) from
      (one_le_div (by linarith only [h.tpos])).mpr (by linarith only [hQ,h.tle]))
    linarith only [h.dim,h.pnn,h.qnn,one_div_pos.mpr base_positive,
      one_div_pos.mpr (show 0 < ξ/1000 by linarith only [h.xpos]),hl]

end LogRank.ScalePrice
