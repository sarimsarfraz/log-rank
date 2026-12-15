module
public import LogRank.Degree
public import LogRank.Difference.Count
public import LogRank.ChartSpec

/-! A communication theorem assuming a bound on conjugacy classes of differences. -/
@[expose] public section
noncomputable section
namespace LogRank.Difference
open Real Finset Subgroup GroupEntropy TwoThirds
open scoped Classical Matrix

variable {G S I : Type} [Group G] [Group S]

lemma logarithm {k d s : ℕ} (hs : 0 < s) (hd : 0 < d) (he : s ≤ (d^2 + 1)^k) :
    log (s:ℝ) ≤ k * (2 * log (2*(d:ℝ))) := by
  have hh : (d:ℝ)^2 + 1 ≤ (2*(d:ℝ))^2 := by
    have h : 1 ≤ (d:ℝ) := Nat.one_le_cast.mpr hd
    nlinarith
  have h := log_le_log (Nat.cast_pos.mpr hs) (Nat.cast_le.mpr he)
  rw [Nat.cast_pow,Nat.cast_add,Nat.cast_pow,Nat.cast_one,log_pow] at h
  have hm := log_le_log (by positivity) hh
  rw [log_pow,Nat.cast_ofNat] at hm
  exact h.trans (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))

theorem quadratic (h : FewDifferences S) : QuadraticDegree S := by
  intro ι _ _ _ ρ hi hu
  obtain ⟨X,T,hx,ht,he,hc⟩ := h
  have hk : 0 < (T.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ht)
  have hh := logarithm (card_pos.mpr hx) Fintype.card_pos (count ⟨ρ,hu⟩ he hi)
  apply le_of_mul_le_mul_right _ (pow_pos hk 2)
  refine hc.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (log_natCast_nonneg _) hh 2) (by norm_num)).trans_eq ?_)
  ring

end LogRank.Difference
