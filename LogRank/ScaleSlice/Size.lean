module
public import LogRank.ScaleSlice.Direction

/-! Moment order and the quantitative margins for the finite slice argument. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleSlice
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleSigns

variable {X I J S : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype S]
  {μ ν : Law X} {u : X → J → ℝ} {v : X → I → ℝ} {F : S → Matrix I J ℝ}
  {a K D B R c b p T : ℝ} {n L : ℕ}

lemma order_choice (h : Room K a B) (hD : 1 ≤ D) (hd : D ≤ B) :
    ∃ n : ℕ, 1 ≤ n ∧ 2*K^D ≤ 4^n ∧ 128*(n:ℝ) ≤ (K^(a/64))^2 := by
  have hk : 0 < K := by linarith [h.two]
  have hl : 1 ≤ log K := by linarith [h.four,h.log_ge]
  have hb : 1 ≤ B * log K := one_le_mul_of_one_le_of_one_le (by linarith [h.four]) hl
  have hf : 1 ≤ log 4 := by
    have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at hh
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num at *
    linarith
  let n := ⌈2*B*log K⌉₊
  have hn : 2*B*log K ≤ n := Nat.le_ceil _
  refine ⟨n,by exact_mod_cast (by linarith : (1:ℝ) ≤ n),?_,?_⟩
  · rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity),log_rpow hk,log_pow]
    linarith only [hb,hn,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
      mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ log K),
      le_mul_of_one_le_right (Nat.cast_nonneg n) hf]
  · have hg := h.growth
    have ht : 4 ≤ K^(a/64) := by linarith
    have hn' : (n:ℝ) < 2*B*log K+1 := Nat.ceil_lt_add_one (by linarith)
    nlinarith only [hg,hb,hn',ht]

lemma small_ratio (h : Room K a B) (hR : 0 < R) (hr : log R ≤ B) :
    R ≤ K^(a/64) := by
  have hk : 0 < K := by linarith [h.two]
  rw [← log_le_log_iff hR (by positivity),log_rpow hk]
  linarith only [h.four,h.exponent,hr]

lemma variance_small (h : Room K a B) (hr : 0 < R) (hr' : log R ≤ B)
    (ht : 1 ≤ T) (ht' : T ≤ K^(a/64)) (hn : 128*(n:ℝ) ≤ (K^(a/64))^2) :
    128*(n:ℝ)*(R*T)^2*K^(-a/3) ≤ 1 := by
  have hk : 0 < K := by linarith [h.two]
  have hh := small_ratio h hr hr'
  have ht₀ : 0 < T := by linarith
  rw [show -a/3 = -(a/3) by ring,rpow_neg hk.le,← div_eq_mul_inv,
    div_le_one (by positivity)]
  calc
    _ ≤ (K^(a/64))^2 * (K^(a/64)*K^(a/64))^2 := by gcongr
    _ = (K^(a/64))^6 := by ring
    _ ≤ _ := by
      rw [← rpow_mul_natCast hk.le]
      exact rpow_le_rpow_of_exponent_le (by linarith [h.two])
        (by push_cast; linarith [h.pos])

lemma cost_small (h : Room K a B) (hr : 0 < R) (hr' : log R ≤ B) :
    R * (exp (K^(2*a)) * exp (-(K^(3*a)))) ≤ 1 := by
  have hk : 0 < K := by linarith [h.two]
  have h₁ := h.ge (show a/64 ≤ a by linarith [h.pos])
  have h₂ := h.ge (show a/64 ≤ 2*a by linarith [h.pos])
  have h₃ : K^(3*a) = K^(2*a) * K^a := by
    rw [← rpow_add hk,show 2*a+a = 3*a by ring]
  rw [← log_le_log_iff (by positivity) zero_lt_one,log_one,
    log_mul hr.ne' (by positivity),← exp_add,log_exp,h₃]
  nlinarith only [h.four,hr',h₂,mul_le_mul_of_nonneg_left
    (show 2 ≤ K^a by linarith only [h₁,h.four]) (by positivity : 0 ≤ K^(2*a))]

lemma log_margin (h : Room K a B) : 192/a ≤ log K := by
  rw [div_le_iff₀ h.pos]
  linarith only [h.four,h.exponent]

end LogRank.ScaleSlice
