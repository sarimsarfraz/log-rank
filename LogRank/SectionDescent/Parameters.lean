module

public import LogRank.SectionDescent.Spec
public import LogRank.TwoThirds.Scale

/-!
# Parameters for the descent with bounded simple sections
-/

@[expose] public section
noncomputable section
namespace LogRank.SectionDescent
open GroupEntropy GroupEntropy.Table GroupBranch Solvable.High Finset Real
open scoped Classical

variable {G A : Type} [Group G] [Fintype G] [Fintype A]
  {r : ℕ} {K B : ℝ}

/-- All descendants of the original input use the same rank ceiling and scale. -/
structure Scale (r : ℕ) (K : ℝ) : Prop where
  rank : 0 < r
  level : TwoThirds.level r ≤ K

namespace Scale

lemma large (h : Scale r K) : 1390 ≤ K := (TwoThirds.level_large h.rank).trans h.level
lemma one (h : Scale r K) : 1 ≤ K := (TwoThirds.level_one h.rank).trans h.level
lemma pos (h : Scale r K) : 0 < K := zero_lt_one.trans_le h.one
lemma le (h : Scale r K) : scale r ≤ K := (TwoThirds.scale_le_level h.rank).trans h.level
lemma pow_mono (h : Scale r K) {i j : ℕ} (hij : i ≤ j) : K^i ≤ K^j :=
  pow_le_pow_right₀ h.one hij
lemma self_pow (h : Scale r K) {i : ℕ} (hi : 1 ≤ i) : K ≤ K^i := by
  simpa only [pow_one] using h.pow_mono hi
lemma one_pow (h : Scale r K) (i : ℕ) : 1 ≤ K^i := one_le_pow₀ h.one

/-- Invert the formula for the level to allow arbitrary increases in K. -/
lemma parameter (h : Scale r K) : ∃ t : ℝ, TwoThirds.root r ≤ t ∧
    log K = 2 * 10^13 * t^2 := by
  let t := √(log K / (2 * 10^13))
  have ht : 0 ≤ t := sqrt_nonneg _
  have hk : log K = 2 * 10^13 * t^2 := by
    rw [show t^2 = log K / (2 * 10^13) from
      sq_sqrt (div_nonneg (log_nonneg h.one) (by norm_num))]
    ring
  refine ⟨t, ?_, hk⟩
  have hle := log_le_log (exp_pos _) h.level
  rw [log_exp, hk] at hle
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) ht
  linarith only [hle]

/-- The inverse estimate at an arbitrary enlarged scale. This step also handles the
small rank range where the integer parameter would vanish. -/
theorem threshold (h : Scale r K) (hi : Inverse) (hs : Sections.Small G (K^7))
    (P : Table G A) (f : G → Bool) (hr : (productMatrix f).rank ≤ r)
    (hn : P.DegreeNoFold (P.probability f) (P.active (value f)) (K^501) (K^501)⁻¹) :
    P.magnitude (value f) ≤ K^501 := by
  obtain ⟨t, htle, hk⟩ := h.parameter
  have ht := (TwoThirds.root_nonneg h.rank).trans htle
  let d := ⌊t / 10^13⌋₊
  have hd : (d:ℝ) ≤ t / 10^13 := Nat.floor_le (by positivity)
  have hd' : t / 10^13 < (d:ℝ) + 1 := Nat.lt_floor_add_one _
  refine le_trans ?_ (h.self_pow (by decide : 1 ≤ 501))
  by_cases hp : 1 ≤ d
  · have hp' : 1 ≤ (d:ℝ) := Nat.one_le_cast.mpr hp
    have hd'' : t ≤ 2 * 10^13 * (d:ℝ) := by linarith only [hd',hp']
    refine hi G A P f r d K hs hr hp h.one ?_ ?_ ?_ hn
    · rw [hk]
      linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2, sq_nonneg t]
    · rw [hk]
      linarith only [pow_le_pow_left₀ ht hd'' 2, sq_nonneg (d:ℝ)]
    · exact (TwoThirds.rank_le_pow h.rank (htle.trans hd'')).trans
        (pow_le_pow_left₀ (zero_le_one.trans (TwoThirds.level_one h.rank)) h.level d)
  have h₀ : d = 0 := by omega
  rw [h₀,Nat.cast_zero] at hd'
  have h₁ : (r:ℝ) ≤ TwoThirds.level r ^ 1 :=
    TwoThirds.rank_le_pow h.rank (by push_cast; linarith only [htle,hd'])
  rw [pow_one] at h₁
  exact (P.magnitude_le_rank f).trans ((Nat.cast_le.mpr hr).trans (h₁.trans h.level))

end Scale

end LogRank.SectionDescent
