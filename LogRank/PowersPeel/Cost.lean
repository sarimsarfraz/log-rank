module
public import LogRank.PowersPeel.Deletion

/-!
# Number of labels and total communication for peeling
-/
@[expose] public section
noncomputable section
namespace LogRank.PowersPeel
open Finset Fractional Real
open scoped Classical

def steps (R : ℕ) (A : ℝ) := ⌈(2*(R:ℝ)+1) * exp A⌉₊

def bits (R : ℕ) (A : ℝ) := 2 * Nat.clog 2 (steps R A + 1)

lemma small_of_card {X Y : Type} {S : Finset X} {T : Finset Y} {R : ℕ} (A : ℝ)
    (hs : S.card ≤ 2^R) (ht : T.card ≤ 2^R) : Small S T A (steps R A) := by
  have hp : (2:ℝ)^R ≤ exp R := by
    have hh : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
    exact (pow_le_pow_left₀ (by norm_num) hh _).trans_eq (by rw [← exp_nat_mul,mul_one])
  have hs' : (S.card:ℝ) ≤ exp R := le_trans (by exact_mod_cast hs) hp
  have ht' : (T.card:ℝ) ≤ exp R := le_trans (by exact_mod_cast ht) hp
  have he : 2*(R:ℝ)+1 ≤ (steps R A:ℝ) * exp (-A) := by
    rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    exact Nat.le_ceil _
  unfold Small
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hs' ht' (by positivity) (exp_pos _).le)
    (exp_pos _).le).trans_lt ?_
  rw [← exp_add,← exp_add,exp_lt_one_iff]
  linarith only [he]

lemma clog_bound {n : ℕ} (hn : 1 ≤ n) : (Nat.clog 2 n:ℝ) ≤ 2 * log (n:ℝ) + 1 := by
  have hh := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [log_inv] at hh
  have h₂ : 1/2 ≤ log 2 := by linarith only [hh]
  have hl := log_nonneg (Nat.one_le_cast (α := ℝ) |>.mpr hn)
  let t := ⌈2 * log (n:ℝ)⌉₊
  have h : n ≤ 2^t := by
    have hv : 2 * log (n:ℝ) ≤ t := Nat.le_ceil _
    suffices hm : (n:ℝ) ≤ 2^t by exact_mod_cast hm
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow]
    linarith only [hv,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg t)]
  exact (Nat.cast_le.mpr (Nat.clog_le_of_le_pow h)).trans (Nat.ceil_lt_add_one (by positivity)).le

variable {R : ℕ} {A : ℝ}

lemma bits_bound (hr : 1 ≤ R) (ha : 0 ≤ A) :
    (bits R A:ℝ) ≤ 20 * (1 + A + log (2*(R:ℝ))) := by
  have hr' := Nat.one_le_cast (α := ℝ) |>.mpr hr
  have hp : 1 ≤ exp A := one_le_exp_iff.mpr ha
  have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ (2*(R:ℝ)+1) * exp A)
  have he : ((steps R A + 1 : ℕ):ℝ) ≤ 4 * (2*(R:ℝ)) * exp A := by
    rw [Nat.cast_add,Nat.cast_one,steps]
    linarith only [hh,le_mul_of_one_le_left (exp_pos A).le hr',hp]
  have hl := log_le_log (by positivity) he
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),log_exp] at hl
  have h₂ : 0 ≤ log (2*(R:ℝ)) := log_nonneg (by linarith only [hr'])
  rw [bits,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hl,clog_bound (Nat.succ_pos (steps R A)),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),ha,h₂]

lemma iteration_cost (hr : 1 ≤ R) (ha : 0 ≤ A) :
    2 + (Nat.clog 2 R:ℝ) * bits R A ≤
      100 * (1 + A + log (2*(R:ℝ))) * (1 + log (2*(R:ℝ))) := by
  have hr' := Nat.one_le_cast (α := ℝ) |>.mpr hr
  have h₁ := log_le_log (by positivity : 0 < (R:ℝ)) (by linarith : (R:ℝ) ≤ 2*R)
  have h₂ : 0 ≤ log (2*(R:ℝ)) := log_nonneg (by linarith only [hr'])
  have hc : (Nat.clog 2 R:ℝ) ≤ 2*(1+log (2*(R:ℝ))) := by
    linarith only [clog_bound hr,h₁]
  have ht := mul_le_mul hc (bits_bound hr ha) (Nat.cast_nonneg _) (by positivity)
  have hs : 1 ≤ (1 + A + log (2*(R:ℝ))) * (1 + log (2*(R:ℝ))) :=
    one_le_mul_of_one_le_of_one_le (by linarith only [ha,h₂]) (by linarith only [h₂])
  linarith only [ht,hs]

end LogRank.PowersPeel
