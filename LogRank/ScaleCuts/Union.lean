module
public import LogRank.ScaleCuts.Fixed

/-! Quantitative scalar tail bounds after a pencil union. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord
open ScaleModel (Op)

variable {X U V Z W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
  [Fintype W] [Fintype I] [Fintype J] {A : Matrix Z (U × V) ℝ}
  {u : U → ℝ} {v : V → ℝ} {C D K R a p b ε M : ℝ} {L : ℕ}

variable {B : ℝ}

lemma Room.fourth (h : Room K a B) (hR : 0 < R) (hr : log R ≤ B) :
    R^4 ≤ K^(a/4) := by
  have hk : 0 < K := by linarith [h.two]
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow hk]
  push_cast
  linarith only [h.exponent,h.four,hr]

lemma Room.pencil_union (h : Room K a B) (hR : 0 < R) (hr : log R ≤ B) :
    exp (K^(a/4)) * (2 * exp (-(K^a) * (1/R^2)^2)) ≤ exp (-(K^(a/2))) := by
  have hk : 0 < K := by linarith [h.two]
  let y := K^(a/4)
  have hy : 4 ≤ y := by
    dsimp only [y]
    linarith only [h.four,h.ge (show a/64 ≤ a/4 by linarith [h.pos])]
  have hy' : 0 < y := by linarith
  have h₁ : K^a = y^4 := by
    unfold y
    rw [← rpow_mul_natCast hk.le]
    push_cast
    ring_nf
  have h₂ : K^(a/2) = y^2 := by
    unfold y
    rw [← rpow_mul_natCast hk.le]
    push_cast
    ring_nf
  have h₃ : y^3 ≤ K^a * (1/R^2)^2 := by
    rw [h₁,div_pow,one_pow,← pow_mul,show 2*2 = (4:ℕ) from rfl,
      ← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),pow_succ y 3]
    exact mul_le_mul_of_nonneg_left (h.fourth hR hr) (by positivity)
  rw [h₂,← log_le_log_iff (by positivity) (exp_pos _),log_mul (exp_pos _).ne' (by positivity),
    log_exp,log_mul (by norm_num) (exp_pos _).ne',log_exp,log_exp]
  have h₄ : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  change y + (log 2 + -(K^a)*(1/R^2)^2) ≤ -(y^2)
  nlinarith only [h₃,h₄,hy,mul_le_mul_of_nonneg_right hy (sq_nonneg y)]

lemma room_of_pencil (hk : 2 ≤ K) (hD : 1 ≤ D) (hR : 4 ≤ R)
    (ha : 0 < a) (ha' : a ≤ 1) (hl : 16 ≤ L)
    (hL : (2+D+1/a+log (2*R))^L ≤ log K) :
    Room K a (2+D+1/a+log (2*R)) := by
  have ht := log_nonneg (by linarith : 1 ≤ 2*R)
  have hu := (one_le_div ha).mpr ha'
  exact ⟨hk,ha,by linarith,by linarith,(pow_le_pow_right₀ (by linarith) hl).trans hL⟩

end LogRank.ScaleCuts
