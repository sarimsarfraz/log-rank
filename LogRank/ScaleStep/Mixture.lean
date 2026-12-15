module
public import LogRank.ScaleStep.Second

/-! The second fit and its cost in the width, zero-position cap, and slope. -/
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

lemma inv_omega : Major h.work.ω⁻¹ (10*G) :=
  (major_inv_exp (-10*G)).mono (by linarith)

lemma fit_size : FitSize 1 (4/h.work.ω) h.work.ω (12*G) := by
  have hg := h.large
  refine ⟨by linarith,le_rfl,(le_div_iff₀ h.omega_pos).mpr (by linarith only [h.omega_le]),
    h.omega_pos,Major.one.mono (by linarith),
    (four_major.div h.inv_omega).mono (by linarith),h.inv_omega.mono (by linarith)⟩

lemma fit_cost : Dictionary.expense 1 (4/h.work.ω) h.work.ω (b.s.K^b.rate) ≤
    b.s.K^(b.rate+b.gap) :=
  h.fit_size.ordinary b.s.hk' (by linarith only [h.rate])
    (by linarith only [h.gap_cost,h.gh,h.large])

lemma count : Major h.work.N (2*X) :=
  h.fit_size.count_bound.mono (by linarith only [h.amplification,h.large])

lemma count_one : 1 ≤ h.work.N := count_ge _ _ _

lemma mix : b.start.S ≤ h.work.a.S*h.work.N := by
  apply h.S₁.trans
  exact (Scaled.up (zero_le_one.trans h.slope_one) h.gpos.le).trans
    (le_mul_of_one_le_right (zero_le_one.trans h.work.a.hS) h.count_one)

lemma mix_width (hx : 0 ≤ x) :
    Scaled (h.work.N*(exp G*(exp (20*X)*x))) (25*X) x := by
  have hh := (Scaled.exact_mul (20*X) hx).left (Major.exp_self G)
  exact (hh.left h.count).mono (by linarith only [h.amplification,h.large])

lemma mix_dim : b.d+h.work.N*h.work.a.d ≤ h.work.d₂ := by
  have hd := zero_le_one.trans (d_bound b)
  have hu := h.mix_width hd
  exact ((((Scaled.trivial hd).mono (by linarith only [h.xpos] : 0 ≤ 25*X)).add hu).mono
    (show 25*X+1 ≤ 26*X by linarith only [h.amplification,h.large])).le

lemma mix_high : h.work.N*h.work.a.e ≤ h.work.e₂ :=
  ((h.mix_width (zero_le_one.trans (t_bound b))).mono
    (show 25*X ≤ 26*X by linarith only [h.xpos])).le

lemma mix_cap : b.B₀*b.midCap (4/h.work.ω*h.work.a.P) ≤ h.work.P₂ := by
  have hp := zero_le_one.trans b.start.hP
  have hx : Scaled h.work.a.P (G+10*G) b.start.P :=
    (Scaled.exact_mul (10*G) hp).left (Major.exp_self G)
  have hu := hx.left (four_major.div h.inv_omega)
  have hm := h.mid (mul_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 4) h.omega_pos.le)
    (zero_le_one.trans h.work.a.hP))
  exact (((hm.trans hu).left h.first).mono
    (show G/1000+(G+(2+10*G+(G+10*G))) ≤ 40*G by linarith only [h.large])).le

lemma mix_slope : b.start.P*(h.work.a.S*h.work.N)*2 ≤ h.work.S₂ := by
  have hu := (Scaled.exact_mul G (zero_le_one.trans h.slope_one)).right h.count
  exact (((hu.left h.coeff).right Major.two).mono
    (show 1+(X/2+(2*X+G)) ≤ 6*X by linarith only [h.amplification,h.large])).le

end Frame

end LogRank.ScaleStep
