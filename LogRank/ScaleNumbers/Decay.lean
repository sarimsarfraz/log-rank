module
public import LogRank.ScaleNumbers.Reserves

/-! Dimension and tail savings for cutting a partial coefficient back to its allowed degree. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleNumbers
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts

variable {K D B U V L P S R W M C ξ θ δ ε N r t z d e c b a u v x y : ℝ} {p q m n : ℕ}
variable {s : Stage} {H : ℝ}

lemma four_major : Major 4 2 := by
  convert Major.two.mul Major.two using 1 <;> norm_num

lemma eight_major : Major 8 3 := by
  convert four_major.mul Major.two using 1 <;> norm_num

lemma scale_loss (s : Stage) (r : ℝ) :
    Major (4*s.K^(-r/6)) (2-log s.K*(r/6)) := by
  refine (four_major.mul (Major.scale s.hk0 (-r/6))).mono ?_
  exact le_of_eq (by ring)

lemma field_loss (h : Reserves s H) (hr : 6*s.α ≤ r) :
    Major (4*s.K^(-r/6)) (-100000*H) := by
  exact (scale_loss s r).mono (by linarith only [h.enough (r := r/6) (by linarith),h.large])

lemma squeeze (h : Reserves s H) (hr : s.a ≤ r) :
    (multiplier s.C s.D r)^2 * (4*s.K^(-r/6))^2 ≤ s.K^(-(4*s.α)) := by
  have hu : 18*s.α ≤ r := by
    unfold Stage.a gaugeRate at hr
    linarith only [hr,s.hα]
  have hm := mul_le_mul_of_nonneg_left hu (log_nonneg s.hk')
  refine (((h.multiplier_le hr).pow 2).mul ((scale_loss s r).pow 2)).le_pow s.hk0 ?_
  push_cast
  linarith only [h.extra,h.large,hm]

lemma dimension_saving (h : Reserves s H) (hm : 1 ≤ m)
    (hz : 0 ≤ z) (hz' : z ≤ s.T^m) :
    Major ((s.K^(-(4*s.α)))^m*z) (-200*H) := by
  have ht : Major z (m*(log s.K*s.α)) :=
    ((Major.scale s.hk0 s.α).pow m).smaller hz hz'
  refine (((Major.scale s.hk0 (-(4*s.α))).pow m).mul ht).mono ?_
  have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₂ := le_mul_of_one_le_left
    (mul_nonneg (log_nonneg s.hk') s.hα.le) h₁
  linarith only [h₂,h.extra,h.large]

lemma tail_sum (h : Reserves s H) (hp : (p:ℝ) ≤ H) (hr : 6*s.α ≤ r)
    (hraw : Major (P*S^p) H) : 2^p * (P*S^p*(p*(4*s.K^(-r/6)))) ≤ 1 := by
  have hc : Major (p:ℝ) H := Major.cheap (by positivity) (by linarith)
  refine ((Major.two.pow p).mul (hraw.mul (hc.mul (field_loss h hr)))).le_one ?_
  linarith only [h.large,hp]

lemma moment_tail (h : Reserves s H) (hp : (p:ℝ) ≤ H) (hm : 1 ≤ m)
    (hz : 0 ≤ z) (hz' : z ≤ s.T^m) (hraw : Major (P*S^p) H)
    (he : Major ε⁻¹ H) :
    (p+1:ℝ)^2 * ((4*(2*(s.K^(-(4*s.α)))^m*z + 2*(exp (-100*H))^2)*
      (8^p*(2*P*S^p))^2)/ε^2) ≤ 1/2 := by
  have hc : Major (p+1:ℝ) H := Major.cheap (by positivity) (by linarith)
  have hx := Major.two.mul (dimension_saving h hm hz hz')
  have hy := Major.two.mul (((Major.exp_self (-100*H)).pow 2).mono
    (show (2:ℕ)*(-100*H) ≤ -200*H by push_cast; linarith))
  have hu := four_major.mul (hx.add_same hy)
  have hv := ((eight_major.pow p).mul (Major.two.mul hraw)).pow 2
  have hi : Major (ε^2)⁻¹ ((2:ℕ)*H) := by rw [← inv_pow]; exact he.pow 2
  rw [mul_assoc (2:ℝ) _ z, mul_assoc (2:ℝ) P (S^p), le_div_iff₀ zero_lt_two]
  refine (((hc.pow 2).mul ((hu.mul hv).div hi)).mul Major.two).le_one ?_
  push_cast
  linarith only [hp,h.large]

end LogRank.ScaleNumbers
