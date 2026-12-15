module
public import LogRank.Layers.Scale
public import LogRank.RelativeNormalizer

/-! Explicit budgets for composition-factor profiles and representative maps. -/
@[expose] public section
noncomputable section
namespace LogRank.Composition
open GroupEntropy AltChart Layers LinearNormalizer Chief Charts Real
open scoped Classical Matrix

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
  {r : ℕ} {B : ℝ}

def threshold (r : ℕ) (B : ℝ) : ℝ := max B ((L r)^40)

lemma threshold_one (hr : 0 < r) : 1 ≤ threshold r B :=
  le_max_of_le_right (one_le_pow₀ (one hr))

lemma threshold_large (hr : 0 < r) :
    3200000 ≤ (L r)^40 :=
  le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (one_half hr) _)

lemma threshold_index (hr : 0 < r) :
    10^4 * (1 + log (r:ℝ))^2 ≤ threshold r B := by
  apply le_max_of_le_right
  have ht : (10:ℝ)^4 ≤ (L r)^38 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (one_half hr) _)
  rw [show (40:ℕ) = 38+2 by rfl,pow_add]
  exact mul_le_mul ht (pow_le_pow_left₀ (by linarith only [log_natCast_nonneg r]) (base_le hr) 2)
    (sq_nonneg _) (zero_le_one.trans (one_le_pow₀ (one hr)))

lemma large_budget (hr : 0 < r) (h : (L r)^40 ≤ B) :
    (cutoff r (primitiveBudget r B))^2 ≤ B^26 := by
  have hB := (threshold_large hr).trans h
  have hb : 1 ≤ B := le_trans (by norm_num) hB
  have hl := (base_le hr).trans ((le_self_pow₀ (one hr) (by decide : (40:ℕ) ≠ 0)).trans h)
  have hp : primitiveBudget r B ≤ B^6 := by
    have h0 : 0 ≤ 1+B+log (r:ℝ) := by linarith only [hb,log_natCast_nonneg r]
    calc
      _ ≤ 10^5 * (2*B)^5 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ h0 (by linarith) _) (by norm_num)
      _ = 3200000 * B^5 := by ring
      _ ≤ B * B^5 := mul_le_mul_of_nonneg_right hB (pow_nonneg (zero_le_one.trans hb) _)
      _ = _ := by ring
  have h6 : B ≤ B^6 := le_self_pow₀ hb (by decide)
  have h0 : 0 ≤ cutoff r (primitiveBudget r B) := by unfold cutoff; positivity
  refine (pow_le_pow_left₀ h0 (b := B^13) ?_ 2).trans_eq (by ring)
  unfold cutoff
  calc
    _ ≤ 10^4 * (2*B^6)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith only [budget_ge hb r,hb,log_natCast_nonneg r])
        (by linarith only [hl,h6,hp]) _) (by norm_num)
    _ = 40000 * B^12 := by ring
    _ ≤ B * B^12 := mul_le_mul_of_nonneg_right (by linarith only [hB]) (by positivity)
    _ = _ := by ring

def budget (r : ℕ) (B : ℝ) : ℝ := max (B^26) ((L r)^40965)

lemma threshold_budget (hr : 0 < r) :
    (cutoff r (primitiveBudget r (threshold r B)))^2 ≤ budget r B := by
  unfold threshold budget
  rcases le_total B ((L r)^40) with h|h
  · rw [max_eq_right h]
    apply le_max_of_le_right
    exact (cover_budget hr (zero_le_one.trans (one_le_pow₀ (one hr))) le_rfl).trans
      (pow_le_pow_right₀ (one hr) (by decide))
  rw [max_eq_left h]
  exact le_max_of_le_left (large_budget hr h)

end LogRank.Composition
