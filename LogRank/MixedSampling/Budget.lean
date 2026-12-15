module

public import LogRank.MixedSampling.Core
public import LogRank.MixedSampling.Sensitive

/-!
# Length, frequency and potential bounds
-/

@[expose] public section
noncomputable section
namespace LogRank.MixedSampling
open Finset
open scoped Classical

variable {I : Type} [DecidableEq I]

theorem exp_le_four : Real.exp 1 ≤ 4 := by
  have h : Real.exp (1/2) ≤ 2 := by
    have he := Real.add_one_le_exp (-(1/2))
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at he
    norm_num at he
    exact he
  calc
    Real.exp 1 = Real.exp (1/2) * Real.exp (1/2) := by rw [← Real.exp_add]; norm_num
    _ ≤ 2 * 2 := mul_self_le_mul_self (Real.exp_pos _).le h
    _ = _ := by norm_num

theorem epoch {m : ℕ} (hm : 0 < m) : (m+1)^m ≤ 4 * m^m := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm
  have he : ((m : ℝ) + 1)^m ≤ 4 * (m : ℝ)^m := by
    rw [← div_le_iff₀ (by positivity : 0 < (m : ℝ)^m), ← div_pow]
    calc
      _ = (1/(m : ℝ) + 1)^m := by congr 1; field_simp; ring
      _ ≤ (Real.exp (1 / (m : ℝ)))^m :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ ≤ 4 := exp_le_four
  exact_mod_cast he

theorem seed_budget {S : Finset (Finset I)} {d : ℕ} (hS : S.card ≤ 2^d) :
    (seeds S).card ≤ 2^(2*d+1) := by
  have h : S.card + 1 ≤ 2^(d+1) := by
    rw [pow_succ]
    have : 1 ≤ 2^d := Nat.one_le_pow d 2 (by decide)
    omega
  refine (seeds_card S).trans ((Nat.mul_le_mul hS h).trans ?_)
  rw [← pow_add, show d+(d+1) = 2*d+1 by omega]

theorem growth_budget {S : Finset (Finset I)} {d : ℕ} (hd : 1 ≤ d) (hS : S.card ≤ 2^d) :
    (M d+1)^(t d) * (seeds S).card < (M d)^(t d) * 2^(quota d) := by
  have hm : 0 < M d := by unfold M; positivity
  have he : (M d+1)^(t d) ≤ 4^(10*d) * (M d)^(t d) := by
    unfold t
    rw [pow_mul',pow_mul' (M d), ← mul_pow]
    exact Nat.pow_le_pow_left (epoch hm) _
  calc
    _ ≤ 4^(10*d) * (M d)^(t d) * 2^(2*d+1) := Nat.mul_le_mul he (seed_budget hS)
    _ = (M d)^(t d) * 2^(2*(10*d)+(2*d+1)) := by
      rw [pow_add 2 (2*(10*d)), pow_mul 2 2 (10*d), show (2:ℕ)^2 = 4 by decide,
        mul_comm _ (M d ^ t d), mul_assoc]
    _ < _ := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (by unfold quota; omega)) (by positivity)

#print axioms growth_budget

end LogRank.MixedSampling
