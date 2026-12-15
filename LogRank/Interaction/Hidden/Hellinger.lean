module
public import LogRank.Interaction.Hidden.Model
public import LogRank.Heat.Pinsker

/-!
# Comparing relative entropy with squared Hellinger distance

An upper bound of m on the surprise of the reference atoms permits
a reverse comparison with constant 9m. In the other direction no such
assumption is needed. Together, these estimates turn a binary mixing
loss into a fixed fraction of the relative entropy.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction.Hidden
open Entropy Entropy.Law Finset Real
open scoped Classical

private theorem small_ratio {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ 4 * y) :
    x * (log x - log y) - x + y ≤ 9 * (√x - √y)^2 := by
  rcases hx.eq_or_lt with he|hx'
  · rw [← he, sqrt_zero, zero_mul, zero_sub, zero_sub, neg_sq, sq_sqrt hy]
    linarith
  have hy' : 0 < y := by linarith
  have hlog := log_le_sub_one_of_pos (div_pos hx' hy')
  rw [log_div hx'.ne' hy'.ne'] at hlog
  have hs : √x ≤ 2 * √y := by
    apply sqrt_le_iff.mpr
    exact ⟨by positivity, by rw [mul_pow, sq_sqrt hy]; linarith⟩
  have hsq : (√x + √y)^2 ≤ 9 * y := by
    refine le_trans (pow_le_pow_left₀ (by positivity) (show √x + √y ≤ 3 * √y by linarith) 2) ?_
    rw [mul_pow, sq_sqrt hy]
    norm_num
  calc
    _ ≤ x * (x / y - 1) - x + y := by gcongr
    _ = (√x - √y)^2 * (√x + √y)^2 / y := by
      rw [← mul_pow, mul_comm (√x - √y), ← sq_sub_sq, sq_sqrt hx, sq_sqrt hy]
      field_simp
      ring
    _ ≤ _ := by
      rw [div_le_iff₀ hy']
      exact (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans_eq (by ring)

private theorem big_ratio {x y m : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y)
    (h : 4 * y < x) (hm : 1 ≤ m) (hm' : -log y ≤ m) :
    x * (log x - log y) - x + y ≤ 9 * m * (√x - √y)^2 := by
  have hs : 2 * √y ≤ √x := by
    apply le_sqrt_of_sq_le
    rw [mul_pow, sq_sqrt hy]
    linarith
  have hsq : x ≤ 4 * (√x - √y)^2 := by
    have h' := pow_le_pow_left₀ (sqrt_nonneg x) (show √x ≤ 2 * (√x - √y) by linarith) 2
    rw [sq_sqrt hx, mul_pow] at h'
    linarith
  have hl : log x - log y ≤ m := by linarith only [log_nonpos hx hx', hm']
  have hp : 0 ≤ m := by linarith
  calc
    _ ≤ x * m := by linarith [mul_le_mul_of_nonneg_left hl hx]
    _ ≤ _ := by
      have h₁ := mul_le_mul_of_nonneg_right hsq hp
      linarith only [h₁, mul_nonneg hp (sq_nonneg (√x - √y))]

variable {G : Type} [Fintype G] {p q r : Law G} {m : ℝ}

def hell (p q : Law G) : ℝ := ∑ x, (√(p x) - √(q x))^2

theorem hell_le_KL (h : p.AC q) : hell p q ≤ p.KL q := by
  have hs := sum_le_sum (s := univ) fun x _ =>
    Heat.hellinger_le (p.nn x) (q.nn x) (h x)
  rw [sum_add_distrib, sum_sub_distrib, p.total, q.total, sub_add_cancel] at hs
  exact hs

theorem KL_le_hell (hm : 1 ≤ m) (hq : ∀ x, 0 < q x → -log (q x) ≤ m)
    (h : p.AC q) : p.KL q ≤ 9 * m * hell p q := by
  have hb (x : G) : p x * (log (p x) - log (q x)) - p x + q x ≤
      9 * m * (√(p x) - √(q x))^2 := by
    rcases le_or_gt (p x) (4 * q x) with hx|hx
    · have hi := small_ratio (p.nn x) (q.nn x) hx
      exact hi.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
    exact big_ratio (p.nn x) (p.le_one x) (q.nn x) hx hm
      (hq x (h x (by linarith [q.nn x])))
  have hs := sum_le_sum (s := univ) fun x _ => hb x
  rw [sum_add_distrib, sum_sub_distrib, p.total, q.total, sub_add_cancel, ← mul_sum] at hs
  exact hs

theorem hell_triangle (p q r : Law G) : hell p q ≤ 2 * (hell p r + hell q r) := by
  unfold hell
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun x _ => ?_
  linarith only [sq_nonneg (√(p x) + √(q x) - 2 * √(r x))]

theorem KL_variance (hm : 1 ≤ m) (hq : ∀ x, 0 < q x → -log (q x) ≤ m)
    (h : p.AC q) (hp : p.AC r) (hr : q.AC r) :
    p.KL q ≤ 18 * m * (p.KL r + q.KL r) := by
  have h₁ := (hell_triangle p q r).trans (mul_le_mul_of_nonneg_left
    (add_le_add (hell_le_KL hp) (hell_le_KL hr)) (by norm_num))
  exact (KL_le_hell hm hq h).trans ((mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ 9 * m by linarith)).trans_eq (by ring))

theorem tv_sq_le_KL (h : p.AC q) : tv p q ^ 2 ≤ p.KL q := by
  have ht := Heat.pinsker p q p.nn q.nn p.total q.total h
  rw [tv, div_pow, div_le_iff₀ (by norm_num : (0:ℝ) < 2^2), mul_comm]
  norm_num
  exact ht

end LogRank.Interaction.Hidden
