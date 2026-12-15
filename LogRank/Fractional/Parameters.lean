module
public import LogRank.Fractional.Size

/-!
# A column-dependent test length

For marginal inclusion p take n = ceil(12puL). The test covers all
required rows with conditional probability at least one half. The bound
p log p ≥ −1 makes the unconditional lower bound independent of p and
removes a logarithmic factor in the inverse coverage u.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional.Size
open Real

lemma miss_power {a b : ℝ} {n : ℕ} (ha : a ≤ 1) (h : b ≤ n * a) :
    (1-a)^n ≤ exp (-b) := by
  refine (pow_le_pow_left₀ (sub_nonneg.mpr ha)
    (show 1-a ≤ exp (-a) by linarith only [add_one_le_exp (-a)]) n).trans ?_
  rw [← exp_nat_mul,exp_le_exp,mul_neg,neg_le_neg_iff]
  exact h

variable {r : ℕ} {u : ℝ} (hr : 1 ≤ r) (hu : 1 ≤ u)
include hr hu

omit hr in
lemma miss_draws : (1-u⁻¹)^draws r u ≤ exp (-(32*u*L r u)) := by
  have hu' := zero_lt_one.trans_le hu
  have ht : 32 * u^2 * L r u ≤ (draws r u:ℝ) := Nat.le_ceil _
  refine miss_power (inv_le_one_of_one_le₀ hu) ?_
  rw [← div_eq_mul_inv,le_div_iff₀ hu']
  linarith only [ht]

lemma total :
    ((limit r u:ℝ)+1) * (r * (limit r u:ℝ) * (1-u⁻¹)^draws r u) ≤ threshold r u / 2 := by
  have hc := limit_le hr hu
  have hc' : (limit r u:ℝ) ≤ exp (6 * L r u) := by linarith only [hc]
  have hb : (r:ℝ) ≤ exp (L r u) :=
    (log_le_iff_le_exp (by positivity)).mp (log_components hr hu).2.1
  have h₂ : (2:ℝ) ≤ exp (L r u) :=
    (log_le_iff_le_exp (by norm_num)).mp (log_components hr hu).1
  have h₀ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hu)
  have hm := miss_draws (r := r) hu
  rw [threshold,div_div,le_div_iff₀ (by norm_num : (0:ℝ) < 2*2)]
  calc
    _ ≤ exp (6 * L r u) * (exp (L r u) * exp (6 * L r u) * exp (-(32*u*L r u))) *
          (exp (L r u) * exp (L r u)) := by gcongr
    _ ≤ _ := by
      simp only [← exp_add, exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left (half hr hu) (zero_le_one.trans hu),
        (weighted hr hu).1,pos hr hu]

lemma test_length (p : ℝ) (hp : u⁻¹ ≤ p) (hp₁ : p ≤ 1) :
    ∃ n ≤ limit r u, 2 * threshold r u ≤ p^n ∧
      ((r:ℝ) * draws r u + 1) * (1-u⁻¹/p)^n ≤ 1/2 := by
  have hu' := zero_lt_one.trans_le hu
  have hp' := (inv_pos.mpr hu').trans_le hp
  have hpu := (inv_le_iff_one_le_mul₀ hu').mp hp
  have hl := pos hr hu
  let n := ⌈p * u * (12 * L r u)⌉₊
  have hn : p * u * (12 * L r u) ≤ (n:ℝ) := Nat.le_ceil _
  have hn' : (n:ℝ) ≤ p * u * (12 * L r u + 1) := by
    have he : (n:ℝ) < p * u * (12 * L r u) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [he,hpu]
  refine ⟨n, Nat.ceil_mono (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left hu'.le hp₁) (by positivity)),?_,?_⟩
  · have hlog : -1 ≤ p * log p := by
      have h := log_le_sub_one_of_pos (inv_pos.mpr hp')
      rw [log_inv] at h
      have he := mul_le_mul_of_nonneg_left h hp'.le
      rw [mul_sub,mul_inv_cancel₀ hp'.ne'] at he
      linarith only [he,hp']
    rw [threshold,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    have he : p^n = exp ((n:ℝ) * log p) := by rw [exp_nat_mul,exp_log hp']
    rw [he, exp_le_exp]
    have hnlog : log p ≤ 0 := log_nonpos hp'.le hp₁
    linarith only [mul_le_mul_of_nonpos_right hn' hnlog,
      mul_le_mul_of_nonneg_right hlog (show 0 ≤ u*(12*L r u+1) by positivity)]
  · have hm : (1-u⁻¹/p)^n ≤ exp (-(12*L r u)) := by
      refine miss_power ((div_le_one hp').mpr hp) ?_
      rw [← mul_div_assoc, le_div_iff₀ hp', ← div_eq_mul_inv, le_div_iff₀ hu']
      linarith only [hn]
    refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (r:ℝ) * draws r u + 1)).trans ?_
    rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith only [basis_le hr hu]

theorem valid : Parameters u⁻¹ r (draws r u) (limit r u) (threshold r u) :=
  ⟨inv_pos.mpr (zero_lt_one.trans_le hu),inv_le_one_of_one_le₀ hu,
    by unfold threshold; positivity,total hr hu,test_length hr hu⟩

end LogRank.Fractional.Size
