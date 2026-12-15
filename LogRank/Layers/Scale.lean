module
public import LogRank.SimpleOrderSpec
public import LogRank.LinearNormalizer.Spec
public import LogRank.AltChart.Cutoff
public import LogRank.TwoThirds.Scale

/-! Uniform polynomial bounds on the two thresholds for large alternating groups. -/
@[expose] public section
noncomputable section
namespace LogRank.Layers
open AltChart AltSlots GroupEntropy Interaction.Clifford Chief Charts Coordinate Finset
open scoped Classical Matrix

variable {G H Γ ι A : Type} [Group G] [Group H] [Group Γ]
  [Fintype G] [Fintype H] [Fintype Γ] [Fintype ι] [DecidableEq ι] [Fintype A]

open Real LinearNormalizer
variable {r d c : ℕ} {B : ℝ}

def L (r : ℕ) : ℝ := 1 + log (2*(r:ℝ))

lemma one_half (hr : 0 < r) : 3/2 ≤ L r := by
  unfold L
  linarith only [TwoThirds.half_le_log hr]

lemma one (hr : 0 < r) : 1 ≤ L r := le_trans (by norm_num) (one_half hr)

lemma base_le (hr : 0 < r) : 1 + log (r:ℝ) ≤ L r := by
  have h := Nat.cast_pos (α := ℝ) |>.mpr hr
  exact add_le_add (le_refl _) (log_le_log h (by linarith))

lemma two (hr : 0 < r) : 2 ≤ (L r)^2 :=
  le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (one_half hr) 2)

lemma square_scale (hr : 0 < r) (hd : 0 < d) (hh : d ≤ r^2) :
    L d ≤ (L r)^3 := by
  have hm : (2*(d:ℝ)) ≤ (2*(r:ℝ))^2 := by
    have h : (d:ℝ) ≤ (r:ℝ)^2 := by exact_mod_cast hh
    nlinarith only [h,sq_nonneg (r:ℝ)]
  have he := log_le_log (by positivity) hm
  rw [log_pow] at he
  push_cast at he
  rw [show 3 = 2+1 from rfl,pow_succ]
  apply le_trans _ (mul_le_mul_of_nonneg_right (two hr) (zero_le_one.trans (one hr)))
  unfold L
  linarith

lemma scale (hr : 0 < r) (hB : B ≤ (L r)^c) :
    1 + B + log (r:ℝ) ≤ (L r)^(2 + (c+1)) := by
  have hL := one hr
  have hb : B ≤ (L r)^(c+1) := hB.trans (pow_le_pow_right₀ hL (Nat.le_succ _))
  have hl := (base_le hr).trans (le_self_pow₀ hL (show c+1 ≠ 0 by omega))
  rw [pow_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right (two hr)
    (zero_le_one.trans (one_le_pow₀ hL)))
  linarith

def grow (k c : ℕ) := 30 + (2 + (c+1)) * k

lemma inflate (hr : 0 < r) (hb : 0 ≤ B) (hB : B ≤ (L r)^c)
    {a : ℝ} (ha : a ≤ 10^5) (k : ℕ) :
    a * (1 + B + log (r:ℝ))^k ≤ (L r)^(grow k c) := by
  have h : a ≤ (L r)^30 :=
    ha.trans (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (one_half hr) _))
  have ht : 0 ≤ 1 + B + log (r:ℝ) :=
    add_nonneg (add_nonneg zero_le_one hb) (log_natCast_nonneg _)
  rw [grow,pow_add,pow_mul]
  exact mul_le_mul h (pow_le_pow_left₀ ht (scale hr hB) _) (pow_nonneg ht _)
    (zero_le_one.trans (one_le_pow₀ (one hr)))

def exponent (c : ℕ) := grow 2 (grow 5 c) * 2

lemma budget_nonneg (r : ℕ) (hb : 0 ≤ B) : 0 ≤ primitiveBudget r B := by
  have := log_natCast_nonneg r
  unfold primitiveBudget
  positivity

lemma cover_budget (hr : 0 < r) (hb : 0 ≤ B) (hB : B ≤ (L r)^c) :
    (cutoff r (primitiveBudget r B))^2 ≤ (L r)^(exponent c) := by
  rw [exponent,pow_mul]
  exact pow_le_pow_left₀
    (le_trans (by norm_num) (cutoff_large (budget_nonneg r hb)))
    (inflate hr (budget_nonneg r hb) (inflate hr hb hB le_rfl 5) (by norm_num) 2) 2

end LogRank.Layers
