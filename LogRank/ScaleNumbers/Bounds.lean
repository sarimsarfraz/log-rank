module
public import LogRank.ScaleNumbers.Shifts

/-! Numerical conditions for a centered complement with its high part projected. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleNumbers
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts

variable {K D B U V L P S R W M C ξ θ δ ε N r t z d e c b a u v x y : ℝ} {p q m n : ℕ}
variable {s : Stage} {H : ℝ}

namespace Reserves
variable (h : Reserves s H)
include h

lemma pair_size (hR : 4 ≤ R) (hr : Major R H) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hi : Major δ⁻¹ H) (ht : 0 < t) (he : 0 ≤ e)
    (hx : 2*d+1 ≤ s.K^s.D) (hy : 2*e ≤ s.K^s.D)
    (hz : e*t⁻¹ ≤ s.T^2) (hp : 4*P ≤ R) :
    s.PairSize d e e t P R δ (δ/2) := by
  have hf := alpha_final s
  have ha := s.hα
  have hu : s.α ≤ finalRate := by linarith
  have h₀ : 0 < δ/2 := by positivity
  have h₁ : δ/2 ≤ 1 := by linarith
  have h₂ : Major (δ/2)⁻¹ (100*H) := by
    rw [inv_div,div_eq_mul_inv]
    exact (Major.two.mul hi).mono (by linarith only [h.large])
  have hg := h.reg_size (by norm_num [base,finalRate] : 0 < finalRate)
    (by norm_num [base] : base/64 ≤ 1)
    (by unfold finalRate at hf ⊢; linarith)
    (by norm_num : (0:ℝ) ≤ 1) (by linarith only [h.large])
  refine ⟨hR,h₀,h₁,h.for_rate hu,?_,h.relative hu (by linarith) h₀ h₁
    (hr.mono (by linarith only [h.large])) h₂,hx,hy,by linarith only [he,hy],ht,hp,hd.le,
    h.small_pair ht he hz hr hd hi h₀.le le_rfl⟩
  simpa only [show (2:ℝ)+1 = 3 by norm_num] using hg.large

lemma mean_loss (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 4*(x*(y*4)) ≤ R)
    (hR : Major R H) (hd : 0 < δ) (hi : Major δ⁻¹ H) :
    x*(y*s.K^(-(base/128))) ≤ δ := by
  have hh := hR.smaller (mul_nonneg hx hy)
    (show x*y ≤ R by linarith only [hp,mul_nonneg hx hy])
  rw [← mul_assoc]
  refine (hh.mul (h.drop (by linarith only [alpha_rate s,s.hα] : s.α ≤ base/128))).le_of_inv
    hi hd ?_
  linarith only [h.large]

lemma weak_restrict (hx : 0 < x) (hy : 0 < y) (hp : 4*(x*(y*4)) ≤ R)
    (hR : Major R H) (hd : 0 < δ) (hi : Major δ⁻¹ H) :
    log (x*(y*2)/(4*δ)) + s.K^(base/64) ≤ s.K^(base/32) := by
  have hr := hR.smaller (by positivity : 0 ≤ x*(y*2)/4)
    (by linarith only [hp,mul_nonneg hx.le hy.le])
  rw [show x*(y*2)/(4*δ) = x*(y*2)/4/δ by ring]
  exact h.restrict (((hr.div hi).log_le (by positivity)).trans (by linarith only [h.large] : H+H ≤ 1000*H))

lemma stable (hx : 0 ≤ x) (hraw : x*x ≤ R) (hR : Major R H)
    (hd : 0 < δ) (hi : Major δ⁻¹ H) (ht : δ ≤ θ/4) :
    x*x*(2*s.K^(-(3*base)/3)) ≤ θ/4 := by
  have hh := hR.smaller (mul_nonneg hx hx) hraw
  rw [neg_div]
  refine le_trans (b := δ) ?_ ht
  refine (hh.mul (Major.two.mul (h.drop ?_))).le_of_inv hi hd ?_
  · linarith only [alpha_rate s,s.hα]
  · linarith only [h.large]

end Reserves

end LogRank.ScaleNumbers
