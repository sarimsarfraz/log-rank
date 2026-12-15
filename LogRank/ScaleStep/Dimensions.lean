module
public import LogRank.ScaleStep.Scaled

/-! Common dimension bound for all levels, including the temporary sums of spaces. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleStep
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleNumbers

variable {b : Step} {s : Stage} {G X V F H U R B P S d e t z a x y u v : ℝ}
  {n m p q : ℕ}

def ceiling (b : Step) := b.s.T^(b.n+2)

lemma l_le_t (b : Step) : b.l ≤ b.t := by
  exact pow_le_pow_right₀ b.s.ht (by have := b.hk; omega : halfSize b.n ≤ b.k-1)

lemma t_le_z (b : Step) : b.t ≤ b.z :=
  pow_le_pow_right₀ b.s.ht (by have := b.hk'; omega : b.k-1 ≤ b.n+1)

lemma spread (b : Step) : b.t⁻¹*b.s.T ≤ 1 := by
  rw [inv_mul_le_iff₀ (zero_lt_one.trans_le (t_bound b)),mul_one]
  have h := b.hk
  have := b.hn
  apply le_self_pow₀ b.s.ht
  unfold halfSize at h
  omega

lemma z_le (b : Step) : b.z ≤ ceiling b :=
  pow_le_pow_right₀ b.s.ht (by omega : b.n+1 ≤ b.n+2)

lemma ceiling_one (b : Step) : 1 ≤ ceiling b := one_le_pow₀ b.s.ht

lemma power_units (b : Step) : ceiling b ^ slots b ≤ b.s.K^((b.n+10:ℝ)*slots b) := by
  have he : (b.n:ℝ)+2 ≤ b.n+10 := by linarith
  have hh : 1 ≤ b.s.K := b.s.hk'
  have h₁ : b.s.α * ((b.n:ℝ)+2) ≤ b.n+10 :=
    (mul_le_of_le_one_left (by positivity) (alpha_small b.s)).trans he
  rw [ceiling,Stage.T,← rpow_mul_natCast (zero_le_one.trans hh),
    ← rpow_mul_natCast (zero_le_one.trans hh)]
  apply rpow_le_rpow_of_exponent_le hh
  push_cast
  exact mul_le_mul_of_nonneg_right h₁ (by positivity)

namespace Frame
variable (h : Frame b G X V F H)
include h

lemma width_budget : exp (100*H) ≤ b.s.T :=
  (Major.exp_self _).le_pow b.s.hk0
    (by linarith only [h.reserves.extra,h.reserves.large])

lemma width_le : b.start.W ≤ b.s.T :=
  h.width.le.trans ((exp_le_exp.mpr
    (show H ≤ 100*H by linarith only [h.reserves.large])).trans h.width_budget)

lemma upper (hx : Scaled x (100*H) b.z) : x ≤ ceiling b := by
  rw [ceiling,show b.n+2 = b.n+1+1 by omega,pow_succ']
  exact hx.le.trans (mul_le_mul_of_nonneg_right h.width_budget (zero_le_one.trans (z_bound b)))

lemma capacity (hp : p ≤ slots b) : ceiling b^p ≤ b.s.K^b.s.D :=
  (pow_le_pow_right₀ (ceiling_one b) hp).trans
    ((power_units b).trans (power_up b.s h.dimension))

lemma single : ceiling b ≤ b.s.K^b.s.D := by simpa using h.capacity (slots_pos b)
lemma three : 3 ≤ ceiling b := by
  have hx := h.reserves.many (le_refl b.s.α)
  have ht : 3 ≤ b.s.T := by unfold Stage.T; linarith only [hx,h.reserves.large]
  exact ht.trans (le_self_pow₀ b.s.ht (by omega))

lemma dim_d : b.d ≤ ceiling b := by
  have hg := (Scaled.of_le ((l_le_t b).trans (t_le_z b)) (zero_le_one.trans (z_bound b))).left h.width
  exact h.upper (hg.mono (by linarith only [h.reserves.large]))

lemma dim_e : b.e ≤ ceiling b := by
  have he : b.s.T^b.k ≤ b.z :=
    pow_le_pow_right₀ b.s.ht (by have := b.hk'; omega : b.k ≤ b.n+1)
  exact h.upper (((Scaled.of_le he (zero_le_one.trans (z_bound b))).left h.width).mono
    (by linarith only [h.reserves.large]))

lemma high_dim : b.e*b.t⁻¹ ≤ b.s.T^2 := by
  have ht := zero_lt_one.trans_le (t_bound b)
  rw [← div_eq_mul_inv,div_le_iff₀ ht]
  have he : b.e = b.start.W*b.s.T*b.t := by
    rw [mul_assoc,Step.e,Step.t,← pow_succ',Nat.sub_add_cancel
      (show 1 ≤ b.k by have := b.hk; omega)]
  rw [he,sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h.width_le (zero_le_one.trans b.s.ht)) ht.le

end Frame

end LogRank.ScaleStep
