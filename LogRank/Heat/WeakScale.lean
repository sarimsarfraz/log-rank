module
public import LogRank.Heat.ShiftLists

/-! Explicit numerical estimates for the weak-position bound. -/

@[expose] public section
noncomputable section
namespace LogRank.Heat
open Entropy Entropy.Law Finset Real
open scoped Classical

structure WeakScale (K d : ℝ) (n : ℕ) : Prop where
  one : 1 ≤ K
  large : 1000 ≤ log K
  degree : 1 ≤ d
  count : 1 ≤ n
  small : 10000 * (n:ℝ)^2 * d ≤ K ^ (1/20:ℝ)

def price (T : Grid) (K d : ℝ) (n : ℕ) : ℝ :=
  K ^ (1/100:ℝ) * (K ^ (1/50:ℝ) * (2 * T.err (6 * n * d * log K)))

namespace WeakScale
variable {K d : ℝ} {n : ℕ} {T : Grid} (hs : WeakScale K d n)

include hs

lemma K_pos : 0 < K := zero_lt_one.trans_le hs.one
lemma log_pos : 0 < log K := lt_of_lt_of_le (by norm_num) hs.large
lemma d_pos : 0 < d := zero_lt_one.trans_le hs.degree
lemma count_real : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hs.count
lemma one_le : 1 ≤ (n:ℝ) * d := one_le_mul_of_one_le_of_one_le hs.count_real hs.degree
lemma half : 1/2 ≤ log (2*(n:ℝ)) := by
  have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  exact le_trans (by norm_num at h; exact h)
    (log_le_log (by norm_num) (by linarith [hs.count_real]))

lemma small' : 72 * (n:ℝ) * d ≤ K ^ (1/20:ℝ) := by
  refine le_trans ?_ hs.small
  exact mul_le_mul_of_nonneg_right (by nlinarith [hs.count_real]) hs.d_pos.le

lemma shrink {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : WeakScale K d m := by
  refine ⟨hs.one,hs.large,hs.degree,hm,le_trans ?_ hs.small⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hmn) 2)
    (by norm_num)) hs.d_pos.le

lemma count_le (h : T.Good K) : n ≤ T.A := by
  have hl : 2 * (n:ℝ) ≤ 72 * n * d := by
    have := mul_le_mul_of_nonneg_left hs.degree (Nat.cast_nonneg (α := ℝ) n)
    nlinarith
  have hd := rpow_le_rpow_of_exponent_le hs.one (by norm_num : (1/20:ℝ) ≤ 1/5)
  apply Nat.cast_le (α := ℝ) |>.mp
  linarith [hl.trans (hs.small'.trans (hd.trans h.start))]

lemma price_nn (T : Grid) : 0 ≤ price T K d n := by
  have := hs.K_pos
  have := hs.d_pos
  have := hs.log_pos
  unfold price
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg zero_le_two (T.err_nn (by positivity))))

lemma total_price (h : T.Good K) : (1 + 2 * (n:ℝ)) * price T K d n ≤ 1 := by
  have hk := hs.K_pos
  have hd := hs.d_pos
  have hn := hs.count_real
  have hw : 12 * (6 * n * d) ≤ K ^ (1/5:ℝ) := by
    refine le_trans ?_ (rpow_le_rpow_of_exponent_le hs.one (by norm_num : (1/20:ℝ) ≤ 1/5))
    linarith [hs.small']
  have hu : √(6 * n * d) ≤ 3 * n * d := by
    rw [sqrt_le_left (by positivity)]
    nlinarith [hs.one_le]
  have ht := h.err_small (d := 6 * n * d * log K) (b := 6 * n * d)
    (by positivity) le_rfl hw
  calc
    _ ≤ (3 * n) * (K ^ (1/100:ℝ) * (K ^ (1/50:ℝ) *
        (2 * (192 * (3 * n * d) / K ^ (1/10:ℝ))))) := by
      refine mul_le_mul (by linarith) ?_ (hs.price_nn T) (by positivity)
      unfold price
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (ht.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hu (by norm_num)) (by positivity))) zero_le_two)
          (by positivity)) (by positivity)
    _ = K ^ (3/100:ℝ) * (3456 * n^2 * d) / K ^ (1/10:ℝ) := by
      rw [show (3/100:ℝ) = 1/100 + 1/50 by norm_num,rpow_add hk]
      ring
    _ ≤ K ^ (3/100:ℝ) * K ^ (1/20:ℝ) / K ^ (1/10:ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [hs.small,mul_nonneg (sq_nonneg (n:ℝ)) hd.le]
    _ ≤ 1 := by
      rw [div_le_one (by positivity),← rpow_add hk]
      exact rpow_le_rpow_of_exponent_le hs.one (by norm_num)

lemma terms (h : T.Good K) {a b e : ℝ} (ha : a ≤ 3*d*log K) (hb : b ≤ 3*n*d*log K)
    (he : e ≤ 1) :
    e + (Nat.clog 2 n:ℝ)/T.L * a + 3/((n:ℝ)*T.L) * b + 4 ≤
      1000 * d * log (2 * (n:ℝ)) := by
  have hn : 0 < (n:ℝ) := zero_lt_one.trans_le hs.count_real
  have hl : 0 < (T.L:ℝ) := Nat.cast_pos.mpr T.hL
  have hd := hs.d_pos
  have hp := hs.log_pos
  have h₁ : (Nat.clog 2 n:ℝ)/T.L * a ≤ 18 * d * log (2 * (n:ℝ)) := by
    calc
      _ ≤ 6 * log (2 * (n:ℝ)) / log K * (3*d*log K) :=
        (mul_le_mul_of_nonneg_left ha (by positivity)).trans
          (mul_le_mul_of_nonneg_right (h.cost hs.count) (by positivity))
      _ = _ := by field_simp; ring
  have h₂ : 3/((n:ℝ)*T.L) * b ≤ 54 * d := by
    calc
      _ ≤ 3/((n:ℝ)*T.L) * (3*n*d*(6*T.L)) :=
        mul_le_mul_of_nonneg_left
          (hb.trans (mul_le_mul_of_nonneg_left h.scales_lower (by positivity))) (by positivity)
      _ = _ := by field_simp; ring
  linarith [mul_le_mul_of_nonneg_left hs.half hd.le,hs.degree]

end WeakScale
end LogRank.Heat
