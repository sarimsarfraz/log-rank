module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

/-! The number of disjoint choices and its logarithmic gain. -/
@[expose] public section
noncomputable section
namespace LogRank.AltTuple
open Equiv Equiv.Perm Finset
open scoped Classical Pointwise

variable {s m n d : ℕ} {x : ℝ}

open Real

lemma large (hm : 10^4*(1+x)^2 ≤ (m:ℝ)) :
    100*(1+x) ≤ √(m:ℝ) := by
  have hm' : (100*(1+x))^2 ≤ (m:ℝ) := by linarith only [hm]
  exact le_sqrt_of_sq_le hm'

lemma pool_capacity (hx : 0 ≤ x) (hm : 10^4*(1+x)^2 ≤ (m:ℝ)) (ha : m ≤ 2*n)
    (hs : (s:ℝ) ≤ 4*x) : 5 * (s * ⌈√(m:ℝ)⌉₊) ≤ n ∧ 5*s + 5 ≤ n := by
  have h₁ := large hm
  have h₂ : (⌈√(m:ℝ)⌉₊:ℝ) ≤ 2 * √(m:ℝ) := by
    linarith only [Nat.ceil_lt_add_one (Real.sqrt_nonneg (m:ℝ)),h₁,hx]
  have h₃ : 20*(s:ℝ) ≤ √(m:ℝ) := by linarith only [h₁,hs,hx]
  have h₄ := mul_le_mul h₃ h₂ (Nat.cast_nonneg _) (sqrt_nonneg _)
  have ha' : (m:ℝ) ≤ 2*n := by exact_mod_cast ha
  have h₅ := sq_sqrt (Nat.cast_nonneg (α := ℝ) m)
  constructor
  · have hi : (5:ℝ)*(s*⌈√(m:ℝ)⌉₊) ≤ n := by linarith
    exact_mod_cast hi
  · have hi : 5*(s:ℝ)+5 ≤ n := by linarith [sq_nonneg x]
    exact_mod_cast hi

lemma orbit_cost (hm : 1 ≤ m) (hp : ⌈√(m:ℝ)⌉₊^s ≤ d) :
    ((5*s:ℕ):ℝ)*log (m:ℝ) ≤ 10*log (d:ℝ) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  let r := ⌈√(m:ℝ)⌉₊
  have hr : √(m:ℝ) ≤ (r:ℝ) := Nat.le_ceil _
  have hr' := (sqrt_pos.mpr hm').trans_le hr
  have hh := log_le_log (pow_pos hr' s) (show (r:ℝ)^s ≤ (d:ℝ) by exact_mod_cast hp)
  rw [log_pow] at hh
  have he := log_le_log (sqrt_pos.mpr hm') hr
  rw [log_sqrt hm'.le] at he
  push_cast
  linarith only [hh,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) s)]

end LogRank.AltTuple
