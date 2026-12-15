module
public import LogRank.AltChart.Product
public import LogRank.GroupFourier.Descent
public import LogRank.GroupEntropy.Bound

/-! Numerical charges for the two adaptive records of a type. -/
@[expose] public section
noncomputable section
namespace LogRank.AltChart
open AltProjective Chief Coordinate Finset Subgroup Equiv
open scoped Classical Pointwise commutatorElement

variable {I α T G H : Type} [Fintype α] [DecidableEq α] [Group T] [Group G] [Group H]

open Real

lemma alphabet_log : log (alphabet:ℝ) ≤ 16 := by
  have h : alphabet ≤ 2^16 := by decide
  have hl := log_le_log (Nat.cast_pos.mpr alphabet_pos) (Nat.cast_le (α := ℝ) |>.mpr h)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at hl
  push_cast at hl
  linarith only [hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma log_depth {m : ℕ} (hm : 2 ≤ m) :
    (Nat.clog 2 m:ℝ) ≤ 4 * log (m:ℝ) := by
  have hh := GroupEntropy.half_le_log_two
  have h : 1/2 ≤ log (m:ℝ) := hh.trans (log_le_log (by norm_num) (by exact_mod_cast hm))
  have hc : log (m:ℝ) / log 2 ≤ 2*log (m:ℝ) := by
    apply (div_le_iff₀ (by linarith only [hh])).mpr
    linarith only [mul_le_mul_of_nonneg_left hh (log_natCast_nonneg m)]
  have h' : (Nat.clog 2 m:ℝ) ≤ log (m:ℝ) / log 2 + 1 := GroupBranch.ceil_bits (by omega)
  linarith only [h,hc,h']

variable [Fintype I]

def mass (S : Marks I α) : ℝ := (∑ i, ((S i).card:ℝ)) * log (Fintype.card α)

omit [DecidableEq α] in
lemma charge_le (S : Marks I α) (hm : 2 ≤ Fintype.card α) : (charge S:ℝ) ≤ 32 * mass S := by
  unfold charge mass
  rw [Nat.cast_mul,Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_right (log_depth hm)
    (show 0 ≤ ∑ i, ((S i).card:ℝ) by positivity)]

omit [DecidableEq α] in
lemma record_price {S U : Marks I α} {e b : ℕ} (hm : 2 ≤ Fintype.card α)
    (he : 0 < e) (hb : 0 < b) (hs : mass S ≤ 2 * log e) (hu : mass U ≤ 40 * log b) :
    (alphabet^2)^(charge S + charge U) ≤ (e*b)^40960 := by
  have ht := alphabet_pos
  have hq : ((charge S:ℝ) + charge U) ≤ 1280 * (log e + log b) := by
    linarith only [charge_le S hm,charge_le U hm,hs,hu,log_natCast_nonneg e]
  have ha := mul_le_mul_of_nonneg_left alphabet_log
    (show 0 ≤ (charge S:ℝ) + charge U by positivity)
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_pow,log_pow,log_mul (by positivity) (by positivity)]
  push_cast
  linarith only [hq,ha]

lemma full_price {e b n : ℕ} (he : 0 < e) (hn : n ≤ b^2) :
    n * (e*b)^40960 ≤ (e*b)^40962 := by
  rw [show 40962 = 2 + 40960 from rfl,pow_add]
  exact Nat.mul_le_mul_right _ (hn.trans
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ he) 2))

end LogRank.AltChart
