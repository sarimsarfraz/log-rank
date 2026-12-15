module
public import LogRank.Tangent.Growth

/-! Summing the tangent increments with explicit constants. -/
@[expose] public section
noncomputable section
namespace LogRank.Tangent
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder


variable {a : ℝ} {d N n : ℕ}

def rate (d : ℕ) (a : ℝ) (n : ℕ) : ℝ := log (1 + d / geom a n)

lemma rate_eq (d : ℕ) (ha : 0 < a) (n : ℕ) :
    rate d a n = log (1 + d*a / ((1+a)^(n+1)-1)) := by
  rw [rate,geom_formula ha,div_div_eq_mul_div]

lemma rate_nn (ha : 0 ≤ a) (d n : ℕ) : 0 ≤ rate d a n := by
  have hg := geom_pos ha n
  exact log_nonneg (le_add_of_nonneg_right (by positivity))

lemma geom_lower (ha : 0 ≤ a) (n : ℕ) : (n:ℝ)+1 ≤ geom a n := by
  have h := sum_le_sum (s := range (n+1)) fun k _ =>
    one_le_pow₀ (le_add_of_nonneg_right ha) (n := k)
  simpa [geom] using h

lemma factorial_increment (n : ℕ) :
    ((n:ℝ)+1) * log (n+1:ℝ) - (n:ℝ) * log n ≤ 1 + log (n+1:ℝ) := by
  rcases n.eq_zero_or_pos with rfl|hn
  · simp
  have ht : 0 < (n:ℝ) := by positivity
  have hh := log_le_sub_one_of_pos (show 0 < (n+1:ℝ)/n by positivity)
  rw [log_div (by positivity) ht.ne'] at hh
  have h := mul_le_mul_of_nonneg_right hh ht.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ ht.ne'] at h
  linarith

theorem head_bound (ha : 0 ≤ a) (d N : ℕ) (hN : 0 < (N:ℝ)) :
    ∑ n ∈ range N, rate d a n ≤ (N:ℝ) * (1 + log (1 + d / (N:ℝ))) := by
  let f (n : ℕ) := (n:ℝ) * log n
  have h (n : ℕ) (hn : n ∈ range N) :
      rate d a n ≤ 1 + log (N+d:ℝ) - (f (n+1) - f n) := by
    have h₁ : (n:ℝ)+1 ≤ N := by exact_mod_cast mem_range.mp hn
    have hg := geom_pos ha n
    calc
      _ ≤ log ((N+d:ℝ)/(n+1:ℝ)) := by
        apply log_le_log (by positivity)
        rw [add_div]
        exact add_le_add ((one_le_div (by positivity)).mpr h₁)
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (geom_lower ha n))
      _ ≤ _ := by
        rw [log_div (by positivity) (by positivity)]
        simp only [f,Nat.cast_add,Nat.cast_one]
        linarith [factorial_increment n]
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_sub_distrib,sum_range_sub,sum_const,card_range,nsmul_eq_mul]
  have he : 1 + d / (N:ℝ) = (N+d:ℝ)/N := by rw [add_div,div_self hN.ne']
  rw [he,log_div (by positivity) hN.ne']
  simp only [f,Nat.cast_zero,zero_mul]
  ring

lemma rate_tail (ha : 0 < a) (hN : 2 * (1+d*a) ≤ (1+a)^N) (n : ℕ) :
    rate d a (N+n) ≤ ((1+a)^(n+1))⁻¹ := by
  have hn := one_le_pow₀ (le_add_of_nonneg_right ha.le) (n := n+1)
  have hk : 0 < (1+a)^(N+n+1)-1 :=
    sub_pos.mpr (one_lt_pow₀ (lt_add_of_pos_right 1 ha) (by omega))
  rw [rate_eq d ha]
  apply (log_le_sub_one_of_pos (by positivity)).trans
  rw [add_sub_cancel_left,← one_div,div_le_div_iff₀ hk (by positivity),one_mul,
    Nat.add_assoc,pow_add _ N (n+1)]
  nlinarith [mul_le_mul_of_nonneg_right hN (zero_le_one.trans hn),
    mul_nonneg (show 0 ≤ d*a by positivity) (zero_le_one.trans hn)]

theorem tail_bound (ha : 0 < a) (hN : 2 * (1+d*a) ≤ (1+a)^N) (m : ℕ) :
    ∑ n ∈ range m, rate d a (N+n) ≤ 1/a := by
  let f (n : ℕ) := -((1+a)^n)⁻¹ / a
  have h (n : ℕ) : ((1+a)^(n+1))⁻¹ = f (n+1) - f n := by
    unfold f
    rw [pow_succ]
    field_simp
    ring
  have h' := sum_le_sum (s := range m) fun n _ => (rate_tail ha hN n).trans_eq (h n)
  rw [sum_range_sub] at h'
  refine h'.trans ?_
  simp only [f,pow_zero,inv_one,neg_div]
  linarith [show 0 ≤ ((1+a)^m)⁻¹/a by positivity]

lemma exponent_lower (ha : 0 < a) (ha' : a ≤ 2) : a/3 ≤ log (1+a) := by
  apply le_trans _ (one_sub_inv_le_log_of_pos (by positivity : 0 < 1+a))
  rw [← one_div,le_sub_comm,div_le_iff₀ (by positivity)]
  nlinarith

lemma cutoff_large (ha : 0 < a) (ha' : a ≤ 2)
    {z : ℝ} (hz : 0 < z) (hn : 3*(1+log z) / a ≤ (N:ℝ)) :
    2*z ≤ (1+a)^N := by
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) hz.ne',
    log_pow]
  have h₁ := (div_le_iff₀ ha).mp hn
  have h₂ := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
  linarith [mul_le_mul_of_nonneg_left (exponent_lower ha ha') (Nat.cast_nonneg (α := ℝ) N)]

def series_bound (d : ℕ) (a : ℝ) := 6 * (1 + log (1 + d*a))^2 / a

theorem sum_bound (ha : 0 < a) (ha' : a ≤ 2) (d m : ℕ) :
    ∑ n ∈ range m, rate d a n ≤ series_bound d a := by
  let L := 1 + log (1 + d*a)
  let N := ⌈3*L / a⌉₊
  have hl : 1 ≤ L := le_add_of_nonneg_right (log_nonneg (by
    exact le_add_of_nonneg_right (by positivity)))
  have hl' : 0 < L := by linarith
  have hn : 3*L / a ≤ (N:ℝ) := Nat.le_ceil _
  have hp : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hn
  have hn' : (N:ℝ)*a ≤ 5*L := by
    have h : (N:ℝ) < 3*L/a + 1 := Nat.ceil_lt_add_one (by positivity)
    have ht := (lt_div_iff₀ ha).mp (show (N:ℝ) - 1 < 3*L/a by linarith)
    linarith
  have hN := cutoff_large ha ha' (by positivity : 0 < 1+d*a) hn
  have hu : 1 + log (1 + d / (N:ℝ)) ≤ L := by
    have h : (d:ℝ)/N ≤ d*a := by
      rw [div_le_iff₀ hp,mul_assoc]
      exact le_mul_of_one_le_right (by positivity) (by linarith [(div_le_iff₀ ha).mp hn])
    exact add_le_add_right (log_le_log (by positivity) (by linarith)) _
  calc
    _ ≤ ∑ n ∈ range (N+m), rate d a n := sum_le_sum_of_subset_of_nonneg
      (range_mono (by omega)) (fun i _ _ => rate_nn ha.le d i)
    _ ≤ (N:ℝ)*L + 1/a := by
      rw [sum_range_add]
      exact add_le_add ((head_bound ha.le d N hp).trans (mul_le_mul_of_nonneg_left hu hp.le))
        (tail_bound ha hN m)
    _ ≤ _ := by
      change _ ≤ 6*L^2/a
      rw [le_div_iff₀ ha,add_mul,div_mul_cancel₀ _ ha.ne']
      nlinarith [mul_le_mul_of_nonneg_right hn' hl'.le]

theorem rate_summable (ha : 0 < a) (ha' : a ≤ 2) (d : ℕ) :
    Summable (rate d a) :=
  summable_of_sum_range_le (rate_nn ha.le d) (sum_bound ha ha' d)

theorem tsum_bound (ha : 0 < a) (ha' : a ≤ 2) (d : ℕ) :
    ∑' n, rate d a n ≤ series_bound d a :=
  Real.tsum_le_of_sum_range_le (rate_nn ha.le d) (sum_bound ha ha' d)

theorem series_simplify {L : ℝ} {r : ℕ} (hl : 0 < L) (hd : d ≤ r) :
    series_bound d (4/L) ≤ 24 * L * log (2+(r:ℝ)/L)^2 := by
  have h : 1 + d*(4/L) ≤ (2+r/L)^2 := by
    have h₀ : (d:ℝ)/L ≤ (r:ℝ)/L :=
      div_le_div_of_nonneg_right (by exact_mod_cast hd) hl.le
    rw [← mul_div_assoc,mul_comm (d:ℝ),mul_div_assoc]
    nlinarith [sq_nonneg ((r:ℝ)/L)]
  have ht := log_le_log (by positivity) h
  rw [log_pow] at ht
  have hh := log_le_log (by norm_num : (0:ℝ)<2)
    (le_add_of_nonneg_right (by positivity : 0 ≤ (r:ℝ)/L))
  have hh' : 1 + log (1 + d*(4/L)) ≤ 4 * log (2+r/L) := by
    norm_num at ht
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  have hp : 0 ≤ 1 + log (1 + d*(4/L)) :=
    add_nonneg zero_le_one (log_nonneg (le_add_of_nonneg_right (by positivity)))
  rw [series_bound,div_div_eq_mul_div]
  nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hh' 2) hl.le]

end LogRank.Tangent
