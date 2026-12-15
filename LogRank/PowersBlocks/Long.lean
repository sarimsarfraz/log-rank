module
public import LogRank.PowersBlocks.Cost
public import LogRank.PowersBlocks.ShortRank

/-!
# Tensor rank at a growing degree

The support test and the split test are complementary. A product
of rank r and arity m loses at most O(m d² log(2m)) in logarithmic
dimension, without any assumption on its nonzero eigenvalues.
-/
@[expose] public section
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

variable (e : Ensemble X ι)

theorem entropy_deficit (h : Scale m U d)
    (hU : U ≤ 128*m*d*log (2*(m:ℝ))) (hb : log (Fintype.card ι:ℝ) ≤ d*U)
    (hi : e.Isotropic 4) (hc : e.Cap 100 (10^8)⁻¹ (exp U)) (hn : n ≤ m) :
    n * log (Fintype.card ι:ℝ) - e.H n ≤ n * (2200*d^2*log (2*(m:ℝ))) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,zero_mul,zero_sub]
    exact neg_nonpos.mpr (e.ρ 0).H_nonneg
  | succ n ih =>
    have hs := Second.step e (h.shrink (Nat.succ_pos n) hn) hb hi hc
    have hl := log_le_log (by positivity : 0 < 2*((n+1:ℕ):ℝ))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by norm_num))
    have hh := mul_le_mul_of_nonneg_left hl (sq_nonneg d)
    have h₁ : n ≤ m := by omega
    have hj := h.bins hU e.card_pos hb h₁
    rw [Nat.cast_succ]
    linarith only [hs,hh,hj,h.d_cost,h.ratio,ih h₁]

lemma Scale.raise_ratio (h : Scale m U d) :
    (m:ℝ)*d*log (2*(m:ℝ)) ≤ m*d^2*log (2*(m:ℝ)) := by
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_self_pow₀ h.ratio (by decide)) h.mpos.le)
    (by linarith only [h.log_degree])

theorem long_ensemble (h : Scale m U d) (hm : 2 ≤ m)
    (hb : log (Fintype.card ι:ℝ) ≤ d*U) (hi : e.Isotropic 4)
    (hc : e.Cap 100 (10^8)⁻¹ (exp U)) :
    m*log (Fintype.card ι:ℝ) - log ((e.ρ m).A.rank:ℝ) ≤
      2200*m*d^2*log (2*(m:ℝ)) := by
  by_cases hU : U ≤ 128*m*d*log (2*(m:ℝ))
  · have he := entropy_deficit e h hU hb hi hc le_rfl
    have hr : e.H m ≤ log ((e.ρ m).A.rank:ℝ) := (e.ρ m).H_le_log_rank
    linarith only [he,hr]
  have hs := short_ensemble e h hm e.card_pos hb hi hc
  rcases min_le_iff.mp hs with hl|hl
  · linarith only [hl,h.raise_ratio,mul_le_mul_of_nonneg_left h.cost h.mpos.le,h.mone]
  exact False.elim (hU (by linarith only [hl]))

theorem long_lift {b : ℕ} (h : Scale m U d) (hm : 2 ≤ m)
    (hr : 0 < R) (hn : R ≤ 3*Fintype.card ι) (hb : log (Fintype.card ι:ℝ) ≤ d*U)
    (hi : e.Isotropic 4) (hc : e.Cap 100 (10^8)⁻¹ (exp U)) (ha : (e.ρ m).A.rank ≤ b) :
    m*log (R:ℝ) - log (b:ℝ) ≤ 10^6*m*d^2*log (2*(m:ℝ)) := by
  have hl := long_ensemble e h hm hb hi hc
  linarith only [hl,lift_dimension (m := m) hr hn (e.ρ m).rank_pos ha,h.raise_ratio,
    mul_le_mul_of_nonneg_left h.cost h.mpos.le,h.mone]

end LogRank.PowersBlocks
