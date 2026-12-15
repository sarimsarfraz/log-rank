module
public import LogRank.TangentChoice.Levels

/-! Logarithms of the integer scales and the final dimension limit. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Real
open TangentStates (exponent)

variable {x y : ℝ}

lemma tower_aux (hy : 10^20 ≤ y) : 4 * log y ≤ y/10000 := by
  have hp : 0 ≤ y := by linarith only [hy]
  have h : √y ≤ y / 80000 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    nlinarith only [mul_le_mul_of_nonneg_right hy hp]
  linarith only [log_sqrt hp,log_le_self (Real.sqrt_nonneg y),h]

lemma tower (hx : 0 < x) (hy : 10^20 ≤ log x) : (log x)^4 ≤ x := by
  have hp : 0 < log x := by linarith only [hy]
  rw [← log_le_log_iff (by positivity) hx,log_pow]
  norm_num
  linarith only [tower_aux hy,hy]

lemma large_nat {n : ℕ} (hn : 1000 ≤ log (n:ℝ)) : 1000 ≤ n := by
  have h := hn.trans (log_le_self (Nat.cast_nonneg _))
  exact_mod_cast h

lemma log_mul_base {n : ℕ} (hn : 1000 ≤ log (n:ℝ)) :
    log (n:ℝ) ≤ log ((100*n:ℕ):ℝ) ∧ log ((100*n:ℕ):ℝ) ≤ 2*log (n:ℝ) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by have := large_nat hn; omega)
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hn'.ne']
  constructor
  · exact le_add_of_nonneg_left (log_nonneg (by norm_num))
  · linarith only [hn,log_le_self (by norm_num : (0:ℝ) ≤ 100)]

lemma log_power {n i : ℕ} (hn : 1000 ≤ log (n:ℝ)) (hi : 1 ≤ i) :
    log (n:ℝ) ≤ log (((100*n)^i:ℕ):ℝ) ∧ log (((100*n)^i:ℕ):ℝ) ≤ 2*i*log (n:ℝ) := by
  rw [Nat.cast_pow,log_pow]
  have hh := log_mul_base hn
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  refine ⟨hh.1.trans (le_mul_of_one_le_left (by linarith only [hh.1,hn]) hi'),?_⟩
  rw [mul_comm (2:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left hh.2 (by positivity)

lemma count_index {F r : ℝ} {n i a m : ℕ} (hn : 1000 ≤ log (n:ℝ))
    (hr : 1 ≤ r) (hF : F = (2+r)^a) (hi : (i:ℝ) ≤ F)
    (hm : m < (100*n)^i) : m+1 ≤ ⌈(n:ℝ)^((2+r)^(a+1))⌉₊ := by
  have hn' : (100:ℝ) ≤ (n:ℝ) := by linarith only [hn,log_le_self (Nat.cast_nonneg (α := ℝ) n)]
  have h : (((100*n)^i:ℕ):ℝ) ≤ (n:ℝ)^((2+r)^(a+1)) := by
    rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
    calc
      _ ≤ ((n:ℝ)^2)^i :=
        pow_le_pow_left₀ (by positivity) (by rw [sq]; gcongr) _
      _ = (n:ℝ)^((2:ℝ)*i) := by rw [rpow_mul_natCast (by positivity),rpow_two]
      _ ≤ _ := by
        apply rpow_le_rpow_of_exponent_le (by linarith only [hn'])
        rw [pow_succ',← hF]
        exact mul_le_mul (by linarith only [hr]) hi (by positivity) (by positivity)
  apply (show m+1 ≤ _ from hm).trans
  exact_mod_cast h.trans (Nat.le_ceil _)
end LogRank.TangentArity.Cut
