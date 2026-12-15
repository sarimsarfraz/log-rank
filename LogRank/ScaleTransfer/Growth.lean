module

public import LogRank.ScaleTransfer.Spec

/-!
# Polynomial bookkeeping

The exponent counts ordinary powers of a common real upper bound.
Multiplication adds exponents. Addition needs one extra power.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


structure Fits (T x : ℝ) (n : ℕ) : Prop where
  base : 2 ≤ T
  nn : 0 ≤ x
  bound : x ≤ T^n

namespace Fits

variable {T x y : ℝ} {m n : ℕ}

lemma one (h : 2 ≤ T) : Fits T 1 0 := ⟨h,zero_le_one,by rw [pow_zero]⟩

lemma small (h : 2 ≤ T) (hx : 0 ≤ x) (ht : x ≤ T) : Fits T x 1 :=
  ⟨h,hx,by rwa [pow_one]⟩

lemma self (h : 2 ≤ T) : Fits T T 1 := small h (by linarith) le_rfl

lemma mono (h : Fits T x n) (hn : n ≤ m) : Fits T x m :=
  ⟨h.base,h.nn,h.bound.trans (pow_le_pow_right₀ (by linarith only [h.base]) hn)⟩

lemma upper (h : Fits T x n) (hn : n ≤ m) : x ≤ T^m := (h.mono hn).bound

lemma lower (h : Fits T x n) (hy : 0 ≤ y) (he : y ≤ x) : Fits T y n :=
  ⟨h.base,hy,he.trans h.bound⟩

lemma mul (h : Fits T x n) (g : Fits T y m) : Fits T (x*y) (n+m) := by
  refine ⟨h.base,mul_nonneg h.nn g.nn,?_⟩
  rw [pow_add]
  exact mul_le_mul h.bound g.bound g.nn (h.nn.trans h.bound)

lemma pow (h : Fits T x n) (m : ℕ) : Fits T (x^m) (n*m) := by
  refine ⟨h.base,pow_nonneg h.nn _,?_⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ h.nn h.bound _

lemma add (h : Fits T x n) (g : Fits T y m) : Fits T (x+y) (max n m+1) := by
  refine ⟨h.base,add_nonneg h.nn g.nn,?_⟩
  rw [pow_succ']
  have hh := h.upper (le_max_left n m)
  exact (add_le_add hh (g.upper (le_max_right _ _))).trans
    ((two_mul _).symm.le.trans (mul_le_mul_of_nonneg_right h.base (h.nn.trans hh)))

lemma ceil (h : Fits T x n) : Fits T (⌈x⌉₊:ℝ) (n+1) := by
  have hh := h.add (one h.base)
  rw [max_eq_left (Nat.zero_le n)] at hh
  exact hh.lower (by positivity) (Nat.ceil_lt_add_one h.nn).le

end Fits

variable {r : ℝ} {n k : ℕ}

lemma log_two_lower : (1:ℝ)/2 ≤ log 2 := by
  linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]

lemma log_four_lower : (1:ℝ) ≤ log 4 := by
  rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
  linarith only [log_two_lower]

lemma absorb_two (hr : 0 < r) (h : 2*n*r ≤ (k:ℝ)) : r^n ≤ 2^k := by
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
  linarith only [h,mul_le_mul_of_nonneg_left (log_le_self hr.le)
    (Nat.cast_nonneg (α := ℝ) n),mul_le_mul_of_nonneg_left log_two_lower
    (Nat.cast_nonneg (α := ℝ) k)]

lemma absorb_three (hr : 0 < r) (h : 4*n*r ≤ (k:ℝ)) : r^n * 3^k ≤ 4^k := by
  have hh : (1:ℝ)/4 ≤ log 4 - log 3 := by
    rw [← log_div (by norm_num) (by norm_num)]
    exact le_trans (by norm_num) (one_sub_inv_le_log_of_pos (by norm_num))
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity)
    (by positivity),log_pow,log_pow,log_pow]
  linarith only [h,mul_le_mul_of_nonneg_left (log_le_self hr.le)
    (Nat.cast_nonneg (α := ℝ) n),mul_le_mul_of_nonneg_left hh
    (Nat.cast_nonneg (α := ℝ) k)]

lemma cards_fit {h : ℕ} {T : ℝ} (hT : 512 ≤ T) (hh : log (2+(h:ℝ)) ≤ T)
    (hk : T^2 ≤ (k:ℝ)) : (h:ℝ)*512 ≤ 4^k := by
  refine le_trans (mul_le_mul_of_nonneg_right (by linarith : (h:ℝ) ≤ 2+h)
    (by norm_num : (0:ℝ) ≤ 512)) ?_
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity)
    (by norm_num),log_pow]
  nlinarith only [hh,hT,hk,log_le_self (by norm_num : (0:ℝ)≤512),
    mul_le_mul_of_nonneg_left log_four_lower (Nat.cast_nonneg (α := ℝ) k)]

end LogRank.ScaleTransfer.Coord
