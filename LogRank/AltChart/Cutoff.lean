module
public import LogRank.AltChart.Price
public import LogRank.AltIndex.Marked

/-! One cutoff for large alternating factors and their unmarked points. -/
@[expose] public section
noncomputable section
namespace LogRank.AltChart
open AltProjective Chief Coordinate Finset Subgroup Equiv
open scoped Classical Pointwise commutatorElement

variable {I α T G H : Type} [Fintype α] [DecidableEq α] [Group T] [Group G] [Group H]

open Real

lemma factorial_exp (k : ℕ) : 2^k ≤ (k+1).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Nat.factorial_succ (k+1)]
    exact Nat.mul_le_mul (by omega) ih

lemma order_alt (hn : 5 ≤ Fintype.card α) :
    (Fintype.card α:ℝ) ≤ 2 + 2 * log (Nat.card (alternatingGroup α) : ℝ) := by
  let _ := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < Fintype.card α by omega)
  obtain ⟨k,hk⟩ : ∃ k, Fintype.card α = k+2 := ⟨Fintype.card α-2,by omega⟩
  have he := two_mul_card_alternatingGroup (α := α)
  rw [Fintype.card_perm,hk] at he
  have h : 2^k ≤ Nat.card (alternatingGroup α) := by
    rw [Nat.card_eq_fintype_card]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [he,← pow_succ']
    exact factorial_exp _
  have h' := log_le_log (by positivity) (Nat.cast_le (α := ℝ) |>.mpr h)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at h'
  rw [hk]
  push_cast
  linarith only [h',mul_le_mul_of_nonneg_left GroupEntropy.half_le_log_two
    (Nat.cast_nonneg k)]

def cutoff (r : ℕ) (B : ℝ) : ℝ := 10^4 * (1 + B + log r)^2

variable {r e m : ℕ} {B : ℝ}

lemma cutoff_large (hB : 0 ≤ B) : 10000 ≤ cutoff r B := by
  have hl := log_natCast_nonneg r
  have ht : 1 ≤ 1+B+log r := by linarith
  unfold cutoff
  linarith only [one_le_pow₀ ht (n := 2)]

lemma cutoff_bound (hB : 0 ≤ B) (he : 0 < e) (hr : e ≤ r) :
    10^4*(1+log (e:ℝ))^2 ≤ cutoff r B := by
  have h := log_le_log (Nat.cast_pos.mpr he) (Nat.cast_le (α := ℝ) |>.mpr hr)
  unfold cutoff
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by linarith only [log_natCast_nonneg e]) (by linarith) _) (by norm_num)

lemma cutoff_order (hB : 0 ≤ B) (hc : cutoff r B ≤ (m:ℝ)) (ha : m ≤ 2*Fintype.card α)
    (h5 : 5 ≤ Fintype.card α) : B < log (Nat.card (alternatingGroup α):ℝ) := by
  have h' : (m:ℝ) ≤ 2 * (Fintype.card α:ℝ) := by exact_mod_cast ha
  have hl := log_natCast_nonneg r
  unfold cutoff at hc
  nlinarith only [order_alt h5,hB,hc,h',hl,sq_nonneg (B+log r)]

end LogRank.AltChart
