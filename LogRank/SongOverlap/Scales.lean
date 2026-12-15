module
public import LogRank.SongOverlap.Drop

/-! The two finite grids and explicit constant bounds. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram.Ridge
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

def levels (d : ℕ) := Nat.clog 2 (4*d)
def steps (d : ℕ) := 8 * levels d + 8
def width (d j : ℕ) : ℝ := 1 / ((16*(d:ℝ))^2 * ((2:ℝ)^j)^6)
def wt (j : ℕ) : ℝ := 1 / (2:ℝ)^j
def atLevel (d : ℕ) (t : ℝ) (j : ℕ) := t * (2 - (j:ℝ) / (levels d:ℝ))
def rate (d : ℕ) (t : ℝ) (j : ℕ) :=
  atLevel d t j * atLevel d t (j+1) / (atLevel d t j - atLevel d t (j+1))

variable {d j k : ℕ} {t : ℝ}

lemma levels_pos (hd : 0 < d) : 0 < levels d := Nat.clog_pos (by decide) (by omega)

lemma pow_lo (d : ℕ) : 4 * (d:ℝ) ≤ 2^levels d := by
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (4*d)

lemma pow_hi (hd : 0 < d) : (2:ℝ)^levels d < 8 * (d:ℝ) := by
  have h : (2:ℕ)^levels d < 8*d := by
    have h₁ : (2:ℕ)^(levels d).pred < 4*d := Nat.pow_pred_clog_lt_self _ (by omega)
    have h₂ : (2:ℕ)^levels d = 2^(levels d).pred * 2 := by
      rw [← pow_succ,Nat.add_one,Nat.succ_pred_eq_of_pos (levels_pos hd)]
    omega
  exact_mod_cast h

lemma log_lo (hd : 0 < d) : (1:ℝ)/2 ≤ log (2*(d:ℝ)) := by
  have ht := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at ht
  have he : (1:ℝ) ≤ d := by exact_mod_cast hd
  exact ht.trans (log_le_log (by norm_num) (by linarith))

lemma levels_bound (hd : 0 < d) : (levels d:ℝ) ≤ 6 * log (2*(d:ℝ)) := by
  have ht := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at ht
  have he : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h₂ : log 2 ≤ log (2*(d:ℝ)) := log_le_log (by norm_num) (by linarith)
  have h₁ := log_le_log (by positivity) (pow_hi hd).le
  rw [log_pow,show 8 * (d:ℝ) = (2:ℝ)^2 * (2*d) by ring,log_mul (by norm_num) (by positivity),
    log_pow] at h₁
  norm_num at h₁
  nlinarith [Nat.cast_nonneg (α := ℝ) (levels d)]

lemma cost_bound (hd : 0 < d) :
    16 * (4 + ((levels d:ℝ)+1)*((steps d:ℝ)+2)) ≤ 10^9 * log (2*(d:ℝ))^2 := by
  have hl := log_lo hd
  have hu := levels_bound hd
  have h₁ : (levels d:ℝ)+1 ≤ 8*log (2*(d:ℝ)) := by linarith
  have h₂ : (steps d:ℝ)+2 ≤ 68*log (2*(d:ℝ)) := by push_cast [steps]; linarith
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by linarith)
  nlinarith [sq_nonneg (log (2*(d:ℝ))-1/2)]

lemma wt_pos (j : ℕ) : 0 < wt j := by unfold wt; positivity
lemma wt_zero : wt 0 = 1 := by norm_num [wt]
lemma wt_le_one (j : ℕ) : wt j ≤ 1 := by
  exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
lemma wt_succ (j : ℕ) : wt (j+1) = wt j / 2 := by rw [wt,wt,pow_succ,div_div]
lemma wt_last (d : ℕ) : wt (levels d) * (d:ℝ) ≤ 1/4 := by
  rw [wt,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [pow_lo d]

lemma width_zero (d : ℕ) : width d 0 = 1/(16*(d:ℝ))^2 := by simp [width]

lemma width_pos (hd : 0 < d) (j : ℕ) : 0 < width d j := by unfold width; positivity

lemma width_succ (d j : ℕ) : width d (j+1) = width d j / 64 := by
  rw [width,width,pow_succ (2:ℝ) j,div_div]
  ring

lemma width_anti (hd : 0 < d) (hj : j ≤ k) : width d k ≤ width d j := by
  unfold width
  gcongr
  norm_num

lemma width_bound (hd : 0 < d) : (width d (levels d))⁻¹ ≤ 10^9 * (d:ℝ)^8 := by
  rw [width,one_div,inv_inv]
  calc
    _ ≤ (16*(d:ℝ))^2 * (8*(d:ℝ))^6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (pow_hi hd).le _) (by positivity)
    _ ≤ _ := by nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) d) 8]

lemma width_top (hd : 0 < d) (hj : j ≤ levels d) :
    4 ≤ 2^steps d * width d j := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (width_anti hd hj) (by positivity))
  rw [width,mul_one_div,le_div_iff₀ (by positivity)]
  rw [show steps d = levels d * 8 + 8 by unfold steps; omega,pow_add,pow_mul]
  have h : (4*(d:ℝ))^2 ≤ ((2:ℝ)^levels d)^2 :=
    pow_le_pow_left₀ (by positivity) (pow_lo d) _
  nlinarith only [mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ ((2:ℝ)^levels d)^6),
    pow_nonneg (by positivity : (0:ℝ) ≤ (2:ℝ)^levels d) 8]

lemma at_zero (d : ℕ) (t : ℝ) : atLevel d t 0 = 2*t := by simp [atLevel,mul_comm]

lemma at_ge (hd : 0 < d) (ht : 1 ≤ t) (hj : j ≤ levels d) :
    t ≤ atLevel d t j := by
  have hL := levels_pos hd
  have he : (j:ℝ) / levels d ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj) (by positivity)
  unfold atLevel
  nlinarith

lemma at_le (ht : 1 ≤ t) (d j : ℕ) : atLevel d t j ≤ 2*t := by
  unfold atLevel
  nlinarith [show (0:ℝ) ≤ (j:ℝ)/levels d by positivity]

lemma at_sub (d j : ℕ) (t : ℝ) :
    atLevel d t j - atLevel d t (j+1) = t/(levels d:ℝ) := by
  simp only [atLevel,Nat.cast_add,Nat.cast_one]
  ring

lemma at_lt (hd : 0 < d) (ht : 1 ≤ t) (j : ℕ) :
    atLevel d t (j+1) < atLevel d t j := by
  rw [← sub_pos,at_sub]
  exact div_pos (by linarith) (by exact_mod_cast levels_pos hd)

lemma rate_pos (hd : 0 < d) (ht : 1 ≤ t) (hj : j < levels d) : 0 ≤ rate d t j := by
  have h := at_ge hd ht (Nat.succ_le_of_lt hj)
  have h' := at_lt hd ht j
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

lemma rate_bound (hd : 0 < d) (ht : 1 ≤ t) (hj : j < levels d) :
    rate d t j ≤ 10^9 * t * log (2*(d:ℝ)) := by
  have hL : 0 < (levels d:ℝ) := by exact_mod_cast levels_pos hd
  have ht' : 0 < t := by linarith
  calc
    _ ≤ 4*t*levels d := by
      rw [rate,at_sub,div_le_iff₀ (div_pos ht' hL)]
      refine (mul_le_mul (at_le ht d j) (at_le ht d (j+1))
        (by linarith [at_ge hd ht (Nat.succ_le_of_lt hj)]) (by positivity)).trans_eq ?_
      field_simp
      ring
    _ ≤ _ := by
      nlinarith [mul_le_mul_of_nonneg_left (levels_bound hd) ht'.le,
        mul_le_mul_of_nonneg_left (log_lo hd) ht'.le]

end LogRank.SongZhang.Gram.Ridge
