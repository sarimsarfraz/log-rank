module
public import LogRank.ScaleModel.ChannelDims

/-! Error and variance budgets for the refreshed witness. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleCuts
namespace ReplaceData

def varianceProduct (b : ReplaceData) := b.variance*b.t⁻¹+b.l⁻¹*b.l⁻¹

namespace Checks
variable {b : ReplaceData} {G R τ δ κ ε : ℝ} (h : b.Checks G R τ δ κ ε)
  {I Z V X : Type} [Fintype I] [DecidableEq I] [Fintype Z] [Fintype V] [Fintype X]
  {n : ℕ} {μ : Law X}

include h
lemma driftCost (hn : n ≤ b.m) :
    b.witnessCap*(n*Channel.drift n b.raw b.cap (finalNoise b.s.K)) ≤ b.ω := by
  have h1 := PowerLimit.one (h.twoG.trans h.GY)
  have h4 := h.Y 4 (by norm_num) ((by norm_num : (4:ℝ) ≤ 100).trans h.bigG)
  have hx := h.mX.mono (Nat.cast_nonneg n) (Nat.cast_le.mpr hn)
  have hy := h.Y _ hx.nn (h.X_le_G hx (by omega))
  have hc := h.Y _ h.capX.nn h.capG
  have hb := h.Y _ h.witnessX.nn h.witnessG
  have ha := (h.rawY.pow n).mul (h1.add (hy.mul h4))
  have hd := hy.mul ((hc.pow n).mul (hc.add (h.rawY.mul h4)))
  have hp := hb.mul (hy.mul (ha.add hd))
  have ht := h.Y_le_R hp (by omega)
  refine le_trans ?_ h.small
  have ht' := ht.trans (le_self_pow₀ h.R1 (by decide : (4:ℕ) ≠ 0))
  refine le_trans (le_of_eq ?_) (mul_le_mul ht' h.center (finalNoise_pos _).le
    (pow_nonneg h.R0.le _))
  unfold Channel.drift finalNoise
  ring

lemma sqrtBound : b.ω ≤ √b.ω := by
  nlinarith only [h.hω,h.hω',sq_sqrt h.hω.le,sqrt_nonneg b.ω]

lemma omegaBound : b.ω ≤ δ :=
  h.sqrtBound.trans ((le_mul_of_one_le_left (sqrt_nonneg _)
    (one_le_pow₀ h.G1)).trans h.fit)

lemma small1 : κ ≤ b.ω :=
  (le_mul_of_one_le_left h.hκ.le (one_le_pow₀ h.R1)).trans h.small

lemma remainderCost (hn : n ≤ b.m) :
    (1+2*(n:ℝ)+4^n)*(G*b.ω+κ) ≤ 2*δ := by
  have hg := h.G0
  have hw := h.hω
  have hk := h.hκ
  refine (mul_le_mul_of_nonneg_right (h.countCost hn) (by positivity)).trans ?_
  have h1 : G*b.ω ≤ G*√b.ω := mul_le_mul_of_nonneg_left h.sqrtBound hg.le
  have h2 : κ ≤ G*√b.ω := h.small1.trans
    (h.sqrtBound.trans (le_mul_of_one_le_left (sqrt_nonneg _) h.G1))
  have h3 : G^2*√b.ω ≤ δ := (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h.G1 (by decide : 2 ≤ (4:ℕ))) (sqrt_nonneg _)).trans h.fit
  linarith only [h3,mul_le_mul_of_nonneg_left (add_le_add h1 h2) hg.le]

omit h in
lemma prod1 (b : ReplaceData) : b.t⁻¹*b.variance ≤ b.varianceProduct := by
  rw [varianceProduct,mul_comm]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

lemma prod2 : b.l⁻¹*b.l⁻¹ ≤ b.varianceProduct := by
  apply le_add_of_nonneg_left
  exact mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (zero_le_one.trans (h.hl.trans h.ht)))

omit h in
lemma gain1 (b : ReplaceData) : 1 ≤ b.gain := by
  have hC := b.s.hc
  have hD := b.s.hd
  have hr := finalRate_pos
  exact Real.one_le_exp_iff.mpr (by positivity)

lemma two (hI : Fintype.card I ≤ b.m)
    (hv : (Fintype.card V:ℝ) ≤ b.h) (hz : (Fintype.card Z:ℝ) ≤ b.z) :
    TwoBound μ I (RealSpace Z) V b.s.K finalRate b.varianceProduct b.projectionCap κ := by
  apply two_bound b.s.multi b.s.hk b.s.hd finalRate_pos finalRate_le h.hε h.hε'
    _ (h.width_product hI hz) h.hκ.le
  · refine le_trans ?_ h.product
    have ht := h.projG.trans h.GR
    have ha : 0 ≤ b.varianceProduct := (mul_self_nonneg _).trans h.prod2
    have hg := gain1 b
    have hh := h.hh
    have he := h.proj1
    change (2*b.gain^(2*Fintype.card I)*b.varianceProduct*Fintype.card V+2*ε^2)*
      b.projectionCap^2 ≤ (2*b.gain^(2*b.m)*b.varianceProduct*b.h+2*ε^2)*R^2
    gcongr
  · have hr := finalRate_pos
    have hd := b.s.hd
    have hnn : 0 ≤ log (2/ε) :=
      log_nonneg ((one_le_div h.hε).mpr (by linarith only [h.hε']))
    refine le_trans ?_ h.multi
    gcongr

lemma pairError {T : Channel Z b.p}
    (hv : (Fintype.card V:ℝ) ≤ b.h) (hf : b.Fits T) {f : X → RealSpace T.Low → ℝ}
    (hr : Recenter μ b.s.K finalRate b.variance f) :
    PairError μ f (RealSpace T.H) V b.t (R/4) κ := by
  have ht := zero_lt_one.trans_le (h.hl.trans h.ht)
  apply pair_error b.s.relative b.s.hk b.s.hd h.R4 finalRate_pos finalRate_le h.hε h.hε' h.rel
    (by linarith only [h.width_pair hf]) (h.width_le (h.width_h hf.high).realCard (by omega))
    (h.width_le (h.width_h hv) (by omega)) hr.bdd (scalar_centered hr.bdd hr.pad) hr.spread
    (sq_nonneg _) ht (by linarith) h.hκ.le
  refine le_trans ?_ h.pair
  have hs : 0 ≤ b.variance := sq_nonneg _
  gcongr
  · exact (exp_pos _).le
  · exact le_rfl

end Checks
end ReplaceData
end LogRank.ScaleModel
