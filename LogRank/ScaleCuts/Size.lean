module
public import LogRank.ScaleCuts.Growth

/-! The miss bound beats the cardinality of the entire grid. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V Z W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
  [Fintype W] [Fintype I] [Fintype J] {A : Matrix Z (U × V) ℝ}
  {u : U → ℝ} {v : V → ℝ} {C D K R a p b ε M : ℝ} {L : ℕ}

variable {B : ℝ} {d : ℕ}

lemma width_bound (hR : 4 ≤ R) (hd : (d:ℝ) ≤ M) (hm : 1 ≤ M) :
    (width d R : ℝ) ≤ 5 * R * M := by
  have hh := width_le d (by linarith : 0 ≤ R)
  nlinarith only [hh,mul_le_mul_of_nonneg_right hd (show 0 ≤ R by linarith),
    hR,le_mul_of_one_le_right (by linarith : 0 ≤ R) hm]

lemma Room.grid (h : Room K a B) (hD : 1 ≤ D) (hd : D ≤ B)
    (hR : 4 ≤ R) (hr : log R ≤ B) (hcard : (d:ℝ) ≤ K^D) :
    (width d R:ℝ)^d < exp ((⌊exp (K^a)⌋₊:ℝ) * exp (-(K^(a/3)))) := by
  have hk : 0 < K := by linarith [h.two]
  have hk' : 1 ≤ K := by linarith [h.two]
  have hM : 1 ≤ K^D := one_le_rpow hk' (by linarith)
  have hw : 0 < (width d R:ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hy : 100*B*log K ≤ K^(a/3) := h.high (by linarith [h.pos])
  have hy' : 400 ≤ K^(a/3) := by
    linarith only [h.four,h.ge (show a/64 ≤ a/3 by linarith [h.pos])]
  have h₁ : K^(a/3) * 3 ≤ K^a := by
    have he : K^a = (K^(a/3))^3 := by
      rw [← rpow_mul_natCast hk.le]
      push_cast
      ring_nf
    rw [he,pow_succ',pow_two]
    gcongr
    nlinarith only [hy']
  have h₂ : 2 ≤ K^a := by linarith
  have h₃ : 5 * R * (K^D)^2 < exp (K^a - 1 - K^(a/3)) := by
    have hr₀ : 0 < R := by linarith
    have hk₀ : 0 ≤ log K := log_nonneg hk'
    rw [← log_lt_iff_lt_exp (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by norm_num) hr₀.ne',log_pow,log_rpow hk]
    push_cast
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5),hr,h₁,hy,hy',
      mul_le_mul_of_nonneg_right hd hk₀,
      le_mul_of_one_le_right (show 0 ≤ B by linarith [h.four])
        (show 1 ≤ log K by linarith [h.four,h.log_ge])]
  rw [← log_lt_iff_lt_exp (by positivity),log_pow]
  calc
    _ ≤ (d:ℝ) * width d R := mul_le_mul_of_nonneg_left
      ((log_le_sub_one_of_pos hw).trans (sub_le_self _ zero_le_one)) (Nat.cast_nonneg _)
    _ ≤ K^D * (5*R*K^D) := mul_le_mul hcard (width_bound hR hcard hM) hw.le (by positivity)
    _ = 5*R*(K^D)^2 := by ring
    _ < _ := h₃.trans_le (by
      rw [sub_eq_add_neg _ (K^(a/3)),exp_add]
      exact mul_le_mul_of_nonneg_right (floor_exp h₂) (exp_pos _).le)

end LogRank.ScaleCuts
