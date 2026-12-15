module
public import LogRank.SongZhang.RectangleSpec

/-! Explicit parameter choices for all prediction and expansion estimates. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

lemma log2_lower : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h
  linarith

lemma log2_upper : log 2 ≤ (1:ℝ) := by
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

structure Scale where
  n : ℝ
  large : 10^18 ≤ n

namespace Scale
variable (r : Scale)

def L : ℝ := log (2*r.n)
def l : ℕ := ⌈r.L⌉₊
def k : ℝ := 1000 * r.n^(1/3:ℝ)
def w : ℝ := r.n / r.k
def M : ℝ := r.n^16
def P : ℝ := r.n^18
def j : ℕ := 50*r.l
def h : ℕ := 2000*r.l^2
def t : ℝ := 128*r.k*((r.h:ℝ)+2)

lemma n_one : 1 ≤ r.n := by linarith [r.large]
lemma n_pos : 0 < r.n := zero_lt_one.trans_le r.n_one
lemma M_one : 1 ≤ r.M := one_le_pow₀ r.n_one
lemma M_pos : 0 < r.M := zero_lt_one.trans_le r.M_one
lemma P_one : 1 ≤ r.P := one_le_pow₀ r.n_one
lemma P_pos : 0 < r.P := zero_lt_one.trans_le r.P_one

lemma L_one : 1 ≤ r.L := by
  have h := log_le_log (by norm_num : (0:ℝ)<2^2)
    (by linarith [r.large] : (2:ℝ)^2 ≤ 2*r.n)
  rw [log_pow] at h
  unfold L
  norm_num at h
  linarith [log2_lower]

lemma L_pos : 0 < r.L := zero_lt_one.trans_le r.L_one

lemma L_upper : r.L ≤ 2*r.n := by
  unfold L
  have h := log_le_sub_one_of_pos (show 0 < 2*r.n by have := r.n_pos; positivity)
  linarith

lemma logn : log r.n ≤ r.L := log_le_log r.n_pos (by linarith [r.n_pos])

lemma le_l : r.L ≤ r.l := Nat.le_ceil _

lemma l_one : 1 ≤ (r.l:ℝ) := r.L_one.trans r.le_l

lemma l_le : (r.l:ℝ) ≤ 2*r.L := by
  have h : (r.l:ℝ) < r.L + 1 := Nat.ceil_lt_add_one r.L_pos.le
  linarith [r.L_one]

lemma k_pos : 0 < r.k := by unfold k; have := r.n_pos; positivity

lemma k_cube : r.k^3 = 10^9 * r.n := by
  unfold k
  rw [mul_pow,← Real.rpow_mul_natCast r.n_pos.le]
  norm_num

lemma k_large : 10^9 ≤ r.k := by
  rw [← pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 10^9) r.k_pos.le (by decide : (3:ℕ) ≠ 0)]
  rw [r.k_cube]
  linarith [r.large]

lemma k_one : 1 ≤ r.k := by linarith [r.k_large]

lemma k_sq : r.k^2 ≤ r.n := by
  apply le_of_mul_le_mul_left _ r.k_pos
  rw [← pow_succ',r.k_cube]
  exact mul_le_mul_of_nonneg_right r.k_large r.n_pos.le

lemma w_mul : r.k*r.w = r.n := by rw [w,mul_div_cancel₀ _ r.k_pos.ne']

lemma k_le_w : r.k ≤ r.w := by
  apply le_of_mul_le_mul_left _ r.k_pos
  rw [r.w_mul,← sq]
  exact r.k_sq

lemma w_one : 1 ≤ r.w := r.k_one.trans r.k_le_w

lemma n_le_wsq : r.n ≤ r.w^2 := by
  rw [← r.w_mul,sq]
  exact mul_le_mul_of_nonneg_right r.k_le_w (zero_le_one.trans r.w_one)

lemma P_bound : 1 + r.M*r.n ≤ r.P := by
  have h : 1 ≤ r.n^17 := one_le_pow₀ r.n_one
  have h' : 2 ≤ r.n := by linarith [r.large]
  have t := mul_le_mul_of_nonneg_left h' (zero_le_one.trans h)
  unfold M P
  linarith

lemma charge : (4/r.k) * (10^8*r.w) ≤ r.k := by
  have h := r.k_pos
  unfold w
  field_simp
  linarith [r.k_cube,r.n_pos]

lemma precision : (1/2 : ℝ)^r.j ≤ 1/r.M := by
  have h := r.M_pos
  rw [← Real.log_le_log_iff (by positivity) (by positivity),log_pow,
    log_div one_ne_zero (by norm_num),log_div one_ne_zero h.ne',log_one,M,log_pow,j]
  push_cast
  linarith [mul_le_mul_of_nonneg_left log2_lower (Nat.cast_nonneg r.l),r.logn,r.le_l,r.l_one]

lemma cutoff : r.P^(2*(r.j+1)+1) ≤ 8^r.h := by
  have hp := r.P_pos
  rw [← Real.log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,P,log_pow,
    show (8:ℝ) = 2^3 by norm_num,log_pow,h,j]
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left (r.logn.trans r.le_l)
    (show (0:ℝ) ≤ 2*(50*(r.l:ℝ)+1)+1 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left log2_lower (sq_nonneg (r.l:ℝ))
  have h₃ := mul_le_mul_of_nonneg_left r.l_one (Nat.cast_nonneg r.l)
  linarith [sq_nonneg (r.l:ℝ)]

lemma t_min : 2 ≤ r.t := by
  have h := mul_nonneg r.k_pos.le (Nat.cast_nonneg r.h)
  unfold t
  linarith [r.k_one]

lemma t_max : r.t ≤ 10^7*r.k*r.L^2 := by
  have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg r.l) r.l_le 2
  have h₂ : 1 ≤ r.L^2 := one_le_pow₀ r.L_one
  unfold t h
  push_cast
  have hk := r.k_pos
  calc
    _ ≤ 128*r.k*(8002*r.L^2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ _ := by linarith [mul_nonneg hk.le (sq_nonneg r.L)]

lemma bill :
    r.j * (r.L * (4/r.k * (10^8*r.w)) + 2) + 1 ≤ 1000*r.k*r.L^2 := by
  have h₁ := mul_le_mul_of_nonneg_left r.charge r.L_pos.le
  have h₂ := one_le_mul_of_one_le_of_one_le r.L_one r.k_one
  have h₃ := one_le_mul_of_one_le_of_one_le r.k_one (one_le_pow₀ r.L_one (n := 2))
  have hk := r.k_pos
  have hl := r.L_pos
  calc
    _ ≤ r.j * (3*r.L*r.k) + 1 :=
      add_le_add (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg r.j)) le_rfl
    _ ≤ 100*r.L * (3*r.L*r.k) + 1 := by
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity)) le_rfl
      unfold j
      push_cast
      linarith [r.l_le]
    _ ≤ _ := by linarith

end Scale
end LogRank.SongZhang.Gram
