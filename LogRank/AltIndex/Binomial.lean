module
public import LogRank.AltIndex.Large
public import Mathlib.Data.Nat.Choose.Bounds

/-! The logarithmic price of moving marked points. -/
@[expose] public section
noncomputable section
namespace LogRank.AltIndex
open AltProjective Sections Equiv Finset Subgroup Real
open scoped Classical Pointwise commutatorElement

variable {α : Type} [Fintype α] [DecidableEq α]

lemma choose_lower {m k : ℕ} (hk : 4*k^2 ≤ m) :
    (m:ℝ)^k ≤ ((m.choose k:ℝ))^2 := by
  have hmk : 2*k ≤ m := by nlinarith only [hk,Nat.mul_self_le_mul_self (Nat.zero_le k),Nat.le_mul_self k]
  have hf : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hc : (m:ℝ)*k^2 ≤ ((m+1-k:ℕ):ℝ)^2 := by
    have h₁ : (m:ℝ) ≤ 2*((m+1-k:ℕ):ℝ) := by exact_mod_cast (show m ≤ 2*(m+1-k) by omega)
    have h₂ : 4*(k:ℝ)^2 ≤ m := by exact_mod_cast hk
    nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg m : (0:ℝ) ≤ m) h₁ 2,
      mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg m)]
  have hfact : (k.factorial:ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
  apply le_trans _ (pow_le_pow_left₀ (by positivity) (Nat.pow_le_choose (α := ℝ) k m) 2)
  rw [div_pow,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (m:ℝ)^k * ((k:ℝ)^k)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf.le hfact _) (by positivity)
    _ = ((m:ℝ)*k^2)^k := by rw [mul_pow,← pow_mul,← pow_mul,mul_comm k 2]
    _ ≤ (((m+1-k:ℕ):ℝ)^2)^k := pow_le_pow_left₀ (by positivity) hc k
    _ = _ := by rw [← pow_mul,← pow_mul,mul_comm 2 k]

lemma choose_price {m k : ℕ} (hm : 0 < m) (hk : 4*k^2 ≤ m) :
    k * log (m:ℝ) ≤ 2 * log (m.choose k:ℝ) := by
  have h := log_le_log (by positivity) (choose_lower hk)
  rw [log_pow,log_pow,Nat.cast_ofNat] at h
  exact h

end LogRank.AltIndex
