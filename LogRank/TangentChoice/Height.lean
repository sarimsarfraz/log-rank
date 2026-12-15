module
public import LogRank.TangentChoice.Span

/-! One exponent supplies both lower thresholds. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Real
open TangentStates (exponent)

def height (a L Lr : ℕ) : ℕ :=
  max (a * 100 + 1) ((a + 2) * depth L Lr + 1)

lemma height_pos (a L Lr : ℕ) : 1 ≤ height a L Lr := by unfold height; omega

variable {K D e r y : ℝ} {n a L Lr : ℕ}

lemma height_first (hr : 1 ≤ r) (hk : 2 ≤ K)
    (hn : (2+r+log (2+log K))^(height a L Lr) ≤ log (n:ℝ)) :
    ((2+r)^a)^100 ≤ log (n:ℝ) ∧ r + log (2+log K) ≤ log (n:ℝ) := by
  have hk' := Real.log_nonneg (show 1 ≤ K by linarith only [hk])
  have h₀ := Real.log_nonneg (show 1 ≤ 2 + log K by linarith only [hk'])
  have hx : 1 ≤ 2+r+log (2+log K) := by linarith only [hr,h₀]
  constructor
  · rw [← pow_mul]
    exact ((pow_le_pow_left₀ (by linarith only [hr] : 0 ≤ 2+r)
      (le_add_of_nonneg_right h₀) _).trans
      (pow_le_pow_right₀ hx (by unfold height; omega : a*100 ≤ height a L Lr))).trans hn
  · have h := le_self_pow₀ hx (Nat.ne_of_gt (height_pos a L Lr))
    linarith only [h,hn]

lemma height_second (hr : 1 ≤ r) (hk : 2 ≤ K) (he : 0 < e) (hr' : 1 ≤ e*r)
    (hn : (2+r+log (n:ℝ))^(height a L Lr) ≤ log K) :
    (2*(2+r)^a*log (n:ℝ))^(depth L Lr) ≤ log (K^e) := by
  let X := 2+r+log (n:ℝ)
  have hy := log_natCast_nonneg n
  have hx : 2+r ≤ X := le_add_of_nonneg_right hy
  have ht : 2 ≤ X := by linarith only [hr,hx]
  have hp : 1 ≤ X := by linarith only [ht]
  have hy' : log (n:ℝ) ≤ X := by unfold X; linarith only [hr]
  have h₁ : 2*(2+r)^a*log (n:ℝ) ≤ X^(a+2) := by
    rw [pow_succ,pow_succ']
    exact mul_le_mul (mul_le_mul ht (pow_le_pow_left₀ (by linarith only [hr]) hx _)
      (by positivity) (by linarith only [ht])) hy' hy (by positivity)
  have h₂ : r*(2*(2+r)^a*log (n:ℝ))^(depth L Lr) ≤ log K := by
    calc
      _ ≤ X*(X^(a+2))^(depth L Lr) := by gcongr; linarith only [hx]
      _ = X^((a+2)*depth L Lr+1) := by rw [← pow_mul, pow_succ' X ((a+2)*depth L Lr)]
      _ ≤ X^(height a L Lr) := pow_le_pow_right₀ hp (le_max_right _ _)
      _ ≤ _ := hn
  rw [log_rpow (by linarith only [hk])]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₂ he.le)
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hr'
lemma height_dim {d : ℝ} (hk : 2 ≤ K) (hr : 1 ≤ r)
    (hd : 1 ≤ d) (hb : d ≤ K^r) (hn : r + log (2+log K) ≤ log (n:ℝ)) :
    log d ≤ n := by
  have hk' := log_nonneg (show 1 ≤ K by linarith only [hk])
  have h := log_le_log (zero_lt_one.trans_le hd) hb
  rw [log_rpow (by linarith only [hk])] at h
  have h₀ := log_nonneg (show 1 ≤ 2+log K by linarith only [hk'])
  have hn' : 0 < (n:ℝ) := by
    by_contra! hx
    rw [le_antisymm hx (by positivity),log_zero] at hn
    linarith only [hn,hr,h₀]
  have hr' := zero_lt_one.trans_le hr
  have hv : r * log K ≤ r * (2+log K) := by gcongr; linarith
  apply (h.trans hv).trans
  rw [← log_le_log_iff (by positivity) hn', log_mul hr'.ne' (by positivity)]
  linarith only [log_le_self hr'.le,hn]

lemma quotient_power (hk : 2 ≤ K) (he : 0 < e) :
    (K^e)^(D/e) = K^D := by
  rw [← Real.rpow_mul (by linarith only [hk]),mul_div_cancel₀ _ he.ne']

lemma root_power (hk : 2 ≤ K) (e : ℝ) :
    K^(e/10^5) = (K^e)^(1/100000:ℝ) := by
  rw [← Real.rpow_mul (by linarith only [hk])]
  congr 1
  ring

lemma root_lower (hk : 2 ≤ K) (e : ℝ) :
    ((K^e)^(1/100000:ℝ))^50 = K^(e/2000) := by
  have h : 0 < K := by linarith only [hk]
  rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_mul h.le]
  congr 1
  push_cast
  ring

end LogRank.TangentArity.Cut
