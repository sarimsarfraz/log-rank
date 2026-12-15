module
public import LogRank.ScaleStep.Dimensions

/-! Products, sums and realified dimensions in the two fits. -/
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

lemma temporary (hp : p+1 ≤ slots b) (hx : 0 ≤ x) (hx' : x ≤ ceiling b) :
    2*x^p+1 ≤ b.s.K^b.s.D := by
  apply le_trans _ (h.capacity hp)
  rw [pow_succ]
  have hh := pow_le_pow_left₀ hx hx' p
  have hc := ceiling_one b
  have hm := one_le_pow₀ hc (n := p)
  linarith only [hh,hm,mul_le_mul_of_nonneg_left h.three (zero_le_one.trans hm)]

lemma product_dim (hx : 0 ≤ x) (hx' : x ≤ ceiling b) :
    b.d^b.p*x ≤ b.s.K^b.s.D := by
  have hc := slots_bound b
  apply le_trans _ (h.capacity (by omega : b.p+1 ≤ slots b))
  rw [pow_succ]
  exact mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans (d_bound b)) h.dim_d _)
    hx' hx (zero_le_one.trans (one_le_pow₀ (ceiling_one b)))

lemma twice_d : 2*b.d^b.p+1 ≤ b.s.K^b.s.D :=
  h.temporary (by have := slots_bound b; omega) (zero_le_one.trans (d_bound b)) h.dim_d

lemma twice_e : 2*b.e ≤ b.s.K^b.s.D := by
  have hh := h.temporary (by have := slots_bound b; omega : 1+1 ≤ slots b)
    (zero_le_one.trans (e_bound b)) h.dim_e
  rw [pow_one] at hh
  linarith only [hh]

lemma compress_dim (hx : 0 ≤ x) (hx' : Scaled x (100*H) b.z) :
    x+1 ≤ b.s.K^b.s.D ∧ x^(b.p+b.q) ≤ b.s.K^b.s.D := by
  have hp := slots_bound b
  have hh := h.upper hx'
  have ht := h.temporary (by omega : 1+1 ≤ slots b) hx hh
  rw [pow_one] at ht
  exact ⟨by linarith only [ht,hx],(pow_le_pow_left₀ hx hh _).trans
    (h.capacity (by unfold Step.q; omega))⟩

lemma dimension_shift (hx : Scaled x (40*X) b.d) : Scaled x (3*H) b.z := by
  have hz := (l_le_t b).trans (t_le_z b)
  have hh : Scaled b.d (H+0) b.z :=
    (Scaled.of_le hz (zero_le_one.trans (z_bound b))).left h.width
  exact (hx.trans hh).mono (by linarith only [h.xh,h.reserves.large])

lemma dimension_high (hx : Scaled x (40*X) b.t) : Scaled x (3*H) b.z :=
  (hx.larger (t_le_z b)).mono (by linarith only [h.xh,h.reserves.large])

end Frame

end LogRank.ScaleStep
