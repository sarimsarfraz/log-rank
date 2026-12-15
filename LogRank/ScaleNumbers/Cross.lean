module
public import LogRank.ScaleNumbers.Pair

/-! Two low projections save a full power of the dimension scale at every parity. -/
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

lemma lower_gain (hW : Major W H) : Major (W/s.T) (-100000*H) := by
  have ht : Major s.T⁻¹ (log s.K*(-s.α)) := by
    rw [Stage.T,← rpow_neg (zero_le_one.trans s.hk')]
    exact Major.scale s.hk0 _
  exact (hW.div ht).mono (by linarith only [h.extra,h.large])

lemma gap_square (hW : Major W H) (he : 0 ≤ e) (hz : e ≤ W*s.T^n)
    (hl : s.T^halfSize n ≤ x) : Major ((x⁻¹*x⁻¹)*e) (-100000*H) := by
  have ht : 0 < s.T := zero_lt_one.trans_le s.ht
  have hx := (pow_pos ht (halfSize n)).trans_le hl
  have hh : s.T^(n+1) ≤ x^2 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hl 2)
    rw [← pow_mul]
    exact pow_le_pow_right₀ s.ht (by unfold halfSize; omega)
  refine (h.lower_gain hW).smaller (by positivity) ?_
  rw [← sq,inv_pow,inv_mul_eq_div,div_le_div_iff₀ (by positivity) ht]
  calc
    _ ≤ W*s.T^n*s.T := mul_le_mul_of_nonneg_right hz ht.le
    _ ≤ W*x^2 := by rw [mul_assoc,← pow_succ]; exact mul_le_mul_of_nonneg_left hh hW.nn

lemma small_product (hm : (m:ℝ)*logGain s ≤ H)
    (ht : 0 < t) (he : 0 ≤ e) (hd : e*t⁻¹ ≤ s.T^2)
    (hgap : Major (x⁻¹*x⁻¹*e) (-100000*H))
    (hR : Major R H) (hd' : 0 < δ) (hi : Major δ⁻¹ H)
    (hε : 0 ≤ ε) (hε' : 2*ε*R ≤ δ) :
    (2*(multiplier s.C s.D finalRate)^(2*m)*
      ((4*s.K^(-finalRate/6))^2*t⁻¹+x⁻¹*x⁻¹)*e + 2*ε^2)*R^2 ≤ δ^2 := by
  let F := multiplier s.C s.D finalRate
  let Y := ((4*s.K^(-finalRate/6))^2*t⁻¹ + x⁻¹*x⁻¹)*e
  have hy : Major Y (-100000*H+1) := by
    unfold Y
    rw [add_mul]
    exact (h.variance ht he hd).add_same hgap
  have hv : Major (F^(2*m)) (6*H) := by
    apply ((final_gain s).pow (2*m)).mono
    push_cast
    linarith only [hm]
  have hd₂ : Major (δ^2)⁻¹ ((2:ℕ)*H) := by rw [← inv_pow]; exact hi.pow 2
  have hh : 2*(2*F^(2*m)*Y*R^2) ≤ δ^2 := by
    refine (Major.two.mul (((Major.two.mul hv).mul hy).mul (hR.pow 2))).le_of_inv
      hd₂ (by positivity) ?_
    push_cast
    linarith only [h.large]
  have he₂ := pow_le_pow_left₀ (mul_nonneg (by positivity) hR.nn) hε' 2
  rw [mul_assoc _ _ e]
  change (2*F^(2*m)*Y + 2*ε^2)*R^2 ≤ δ^2
  linarith only [hh,he₂]

end Reserves

end LogRank.ScaleNumbers
