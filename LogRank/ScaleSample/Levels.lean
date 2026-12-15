module

public import LogRank.ScaleSample.Sizes

/-!
# Width and terminal level of the geometric score scale
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace TransferSize

def step (ξ : ℝ) := gap * exp (1000/ξ)

def bits (ξ : ℝ) := ⌈5000 * (1 + 1/ξ)⌉₊

def layers (R ξ τ : ℝ) := ⌊ξ*log (R/τ)/1000⌋₊

lemma step_pos (ξ : ℝ) : 0 < step ξ := mul_pos gap_pos (exp_pos _)

lemma step_gap {ξ : ℝ} (hx : 0 ≤ ξ) : gap ≤ step ξ :=
  le_mul_of_one_le_right gap_pos.le (one_le_exp_iff.mpr (by positivity))

lemma log_gap : log gap ≤ 300 := by
  rw [gap,log_pow]
  push_cast
  linarith only [log_le_self (by norm_num : (0:ℝ) ≤ 10)]

lemma log_step (ξ : ℝ) : log (step ξ) ≤ 1000*(1 + 1/ξ) := by
  rw [step,log_mul gap_pos.ne' (exp_pos _).ne',log_exp]
  simp only [div_eq_mul_inv]
  linarith only [log_gap]

lemma step_power {ξ : ℝ} (hx : 0 ≤ ξ) : step ξ ^ 2 ≤ (2:ℝ)^bits ξ := by
  have hp := step_pos ξ
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
  have hh := mul_le_mul_of_nonneg_left log_two_lower (Nat.cast_nonneg (α := ℝ) (bits ξ))
  have hb : 5000*(1+1/ξ) ≤ (bits ξ : ℝ) := Nat.le_ceil _
  have ht : 0 ≤ 1/ξ := by positivity
  push_cast
  linarith only [hh,hb,ht,log_step ξ]

lemma bits_upper {ξ : ℝ} (hx : 0 ≤ ξ) : (bits ξ : ℝ) ≤ 5001*(1+1/ξ) := by
  have ht : 0 ≤ 1/ξ := by positivity
  have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ 5000*(1+1/ξ))
  unfold bits
  linarith only [ht,hh]

namespace Sizes

variable {D R e ξ τ m : ℝ}

lemma layers_bound (h : Sizes D R e ξ τ m) :
    (layers R ξ τ : ℝ) ≤ ξ*log (R/τ)/1000 :=
  Nat.floor_le (div_nonneg (mul_nonneg h.expo h.log_ratio) (by norm_num))

lemma layers_le (h : Sizes D R e ξ τ m) : (layers R ξ τ : ℝ) ≤ m := by
  have he := mul_le_of_le_one_left h.log_ratio h.expo_le
  linarith only [h.layers_bound,he,h.log_ratio,h.ratio]

lemma terminal (h : Sizes D R e ξ τ m) (hx : 0 < ξ) :
    R < levelScore τ (step ξ) (layers R ξ τ + 1) := by
  have ht := h.signal
  have hr := h.rp
  rw [levelScore,mul_comm τ,← div_lt_iff₀ ht,step,mul_div_cancel_left₀ _ gap_pos.ne',
    ← log_lt_log_iff (by positivity) (by positivity),log_pow,log_exp]
  rw [← mul_div_assoc,lt_div_iff₀ hx]
  push_cast
  unfold layers
  linarith only [Nat.lt_floor_add_one (ξ*log (R/τ)/1000)]

lemma loss (h : Sizes D R e ξ τ m) {j : ℕ} (hj : j ≤ layers R ξ τ) :
    (τ/R)^ξ * gap^j ≤ 1 := by
  have ht := h.signal
  have hr := h.rp
  have hp := gap_pos
  have hh : (j:ℝ) ≤ ξ*log (R/τ)/1000 := (Nat.cast_le.mpr hj).trans h.layers_bound
  have hl := mul_le_mul_of_nonneg_left log_gap (Nat.cast_nonneg (α := ℝ) j)
  rw [← log_le_log_iff (by positivity) zero_lt_one,log_mul (by positivity) (by positivity),
    log_rpow (by positivity),log_pow,log_one,← inv_div,log_inv]
  linarith only [hh,hl,Nat.cast_nonneg (α := ℝ) j]

lemma step_cap (h : Sizes D R e ξ τ m) :
    log (step ξ) ≤ cap m ∧ log (step ξ ^ layers R ξ τ) ≤ cap m := by
  have hm : 1 ≤ m := by linarith only [h.base]
  have h₁ : 0 < m := h.mp
  have hh := (log_step ξ).trans (mul_le_mul_of_nonneg_left h.exponent (by norm_num))
  have hu : 1000*m*m ≤ cap m := by
    unfold cap
    rw [mul_assoc,← sq,pow_succ m 2,mul_comm (m^2),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hm]) (sq_nonneg m)
  refine ⟨hh.trans ((le_mul_of_one_le_right (by positivity) hm).trans hu),?_⟩
  rw [log_pow,mul_comm]
  exact (mul_le_mul hh h.layers_le (by positivity) (by positivity)).trans hu

end Sizes
end TransferSize
end LogRank.ScaleTransfer.Coord
