module
public import LogRank.ScalePass.Values

/-! The dimension, precision and loss budgets for the explicit schedule. -/
@[expose] public section
noncomputable section
namespace LogRank.ScalePass
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleNumbers

variable {s : Stage} {A U W δ a b x y u v : ℝ} {n m i j k p q : ℕ}

namespace Plan
variable (h : Plan s m A n U W δ)
include h

lemma dimension (hx : x ≤ A) (hy : y ≤ A) (hy' : 0 ≤ y) : x*y ≤ s.D :=
  calc
    x*y ≤ A*A := mul_le_mul hx hy hy' h.lad.ap.le
    _ ≤ s.D := by rw [← sq,h.dim]; exact h.powers (by decide)

lemma xi_product : level A U 212*s.ξ = level A U 112 := by
  rw [h.xi,show 212 = 100+112 by decide,level_add,mul_one_div,mul_comm]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ h.lad.ap.ne')

lemma loss_term (hx : x ≤ A) (hx' : 0 ≤ x) :
    s.C*(s.D+x+x+1)/s.ξ ≤ 4*A^104 := by
  have ha := h.lad.ap
  have hc := s.hc
  have hd := s.hd
  have hr : s.D+x+x+1 ≤ 4*A^3 := by
    linarith only [h.dim,hx,hd,le_self_pow₀ h.lad.base_one (show (3:ℕ) ≠ 0 by decide)]
  calc
    s.C*(s.D+x+x+1)/s.ξ = s.C*(s.D+x+x+1)*A^100 := by rw [h.xi,one_div,div_inv_eq_mul]
    _ ≤ A*(4*A^3)*A^100 := by gcongr; exact h.main
    _ = 4*A^104 := by ring

lemma loss (hx : x ≤ A) (hx' : 0 ≤ x) :
    500+2*level A U 212*s.ξ+s.C*(s.D+x+x+1)/s.ξ ≤ level A U 200 := by
  rw [mul_assoc,h.xi_product]
  linarith only [h.loss_term hx hx',h.lad.power 104,
    h.lad.mono (show 104 ≤ 112 by decide),h.lad.ge 112,h.lad.rise (show 112 < 200 by decide)]

lemma raw (hx : x ≤ A) (hx' : 0 ≤ x) (hi : i ≤ n) :
    100*x^2*(slope n i (level A U 202)+100*level A U 202) ≤ level A U 212 := by
  have hs : slope n i (level A U 202)+100*level A U 202 ≤ level A U 206 :=
    by linarith only [h.slope_bound hi,h.lad.mono (show 202 ≤ 205 by decide),
      h.lad.factor 205,h.lad.pos 205]
  have hh := h.lad.amplify (pow_le_pow_left₀ hx' hx 2) (sq_nonneg _) hs
  linarith only [hh,h.lad.rise (show 208 < 212 by decide),h.lad.pos 208]

lemma cheap (hi : i < 200) : level A U i ≤ level A U 200/1000 :=
  by linarith only [h.lad.rise hi,h.lad.pos i]

lemma inv_eta : Major (exp (-level A U 20))⁻¹ (level A U 200/10) := by
  rw [← exp_neg,neg_neg]
  exact (Major.exp_self _).mono (by
    linarith only [h.cheap (show 20 < 200 by decide),h.lad.pos 200])

lemma many : (m:ℝ)*logGain s ≤ level A U 242 :=
  (h.lad.amp (show (m:ℝ) ≤ A by linarith only [h.bound_m]) (by positivity) h.gain).trans
    (h.lad.mono (by decide))

lemma low : 1000*((arity (n+m):ℝ)+1) ≤ level A U 200 :=
  by linarith only [h.bound_p,h.lad.base_le (show 1 ≤ 1 by decide),
    h.cheap (show 1 < 200 by decide)]

end Plan

end LogRank.ScalePass
