module

public import LogRank.ScaleProduct.Spec
public import LogRank.ScaleTransfer.Stability

/-!
# Uniform parameter choices for the last regularization
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleProduct
open ScaleTransfer ScaleCuts Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

def rate : ℝ := base / 16
def slack : ℝ := base / 32
def tick (K : ℝ) := K^(-slack/3)
def error (K : ℝ) := 4 * K^(-(base/192))

lemma rate_pos : 0 < rate := by norm_num [rate,base]
lemma slack_pos : 0 < slack := by norm_num [slack,base]
lemma slack_le : slack ≤ rate := by norm_num [rate,slack,base]
lemma rate_sub : rate - slack = base/32 := by unfold rate slack; ring

variable {D K q : ℝ} {L : ℕ}

/-- One growth hypothesis will pay for all rate changes, including
the sum of the errors over the retained slots. -/
def Room (K q : ℝ) : Prop := 100000000 * (q + 1) ≤ log K

lemma room_of_growth (hD : 1 ≤ D) (hq : 0 ≤ q)
    (h : (2 + D + q)^(40*(L+1)) ≤ log K) :
    Room K q ∧ (2 + log (2 + (q+1)*2) + log (2*D) + 1/(base/8-rate))^L ≤ log K := by
  let x := 2 + D + q
  have hx : 2 ≤ x := by unfold x; linarith
  have hb : 100000000 * x ≤ x^40 := by
    rw [show (40:ℕ) = 39 + 1 by rfl,pow_succ]
    exact mul_le_mul_of_nonneg_right
      ((by norm_num : (100000000:ℝ) ≤ 2^39).trans (pow_le_pow_left₀ (by norm_num) hx _))
      (by linarith)
  have hu : 2 + log (2 + (q+1)*2) + log (2*D) + 1/(base/8-rate) ≤ 100000000 * x := by
    have h1 := log_le_self (by linarith : 0 ≤ 2+(q+1)*2)
    have h2 := log_le_self (by linarith : 0 ≤ 2*D)
    unfold x rate base
    linarith
  have hl : 0 ≤ 2 + log (2 + (q+1)*2) + log (2*D) + 1/(base/8-rate) := by
    have h1 := log_nonneg (by linarith : 1 ≤ 2+(q+1)*2)
    have h2 := log_nonneg (by linarith : 1 ≤ 2*D)
    unfold rate base
    linarith
  have hn : 1 ≤ x := by linarith
  constructor
  · have ht : x^40 ≤ x^(40*(L+1)) := pow_le_pow_right₀ hn (by omega)
    exact (show 100000000*(q+1) ≤ 100000000*x by unfold x; linarith).trans
      (hb.trans (ht.trans h))
  apply (pow_le_pow_left₀ hl (hu.trans hb) L).trans
  rw [← pow_mul]
  exact (pow_le_pow_right₀ hn (by omega : 40*L ≤ 40*(L+1))).trans h

lemma Room.slack (hr : Room K q) (hq : 0 ≤ q) : 192 / slack ≤ log K := by
  unfold Room at hr
  unfold ScaleProduct.slack base
  linarith

lemma Room.absorb (hr : Room K q) (hk : 2 ≤ K) (hq : 0 ≤ q)
    {x : ℝ} (hx : base/384 ≤ x) :
    4 * (q+1) ≤ K^x := by
  have hp : 0 < K := by linarith
  rw [rpow_def_of_pos hp]
  apply le_trans _ (add_one_le_exp _)
  have he := mul_le_mul_of_nonneg_left hx (log_nonneg (by linarith : 1 ≤ K))
  unfold Room at hr
  unfold base at he
  linarith

lemma Room.stability (hr : Room K q) (hk : 2 ≤ K) (hq : 0 ≤ q) :
    4 * tick K ≤ K^(-(base/128)) := by
  have hp : 0 < K := by linarith
  rw [tick,← le_div_iff₀ (rpow_pos_of_pos hp _),← rpow_sub hp]
  exact (show (4:ℝ) ≤ 4 * (q+1) by linarith).trans
    (hr.absorb hk hq (by unfold ScaleProduct.slack base; norm_num))

lemma Room.total (hr : Room K q) (hk : 2 ≤ K) (hq : 0 ≤ q) :
    (q+1) * error K ≤ K^(-(base/1024)) := by
  have hp : 0 < K := by linarith
  rw [error,← mul_assoc,mul_comm (q+1),← le_div_iff₀ (rpow_pos_of_pos hp _),← rpow_sub hp]
  apply hr.absorb hk hq
  norm_num [base]

lemma error_pos (hk : 2 ≤ K) : 0 < error K := by
  have : 0 < K := by linarith
  unfold error
  positivity

lemma error_sq (hk : 2 ≤ K) : 8 * tick K ≤ error K ^ 2 := by
  have hp : 0 < K := by linarith
  rw [error,mul_pow,← rpow_mul_natCast hp.le,tick,
    show -(base/192) * ((2:ℕ):ℝ) = -slack/3 by unfold slack; push_cast; ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) (rpow_pos_of_pos hp _).le

end LogRank.ScaleProduct
