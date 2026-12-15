module
public import LogRank.GroupFourier.Coset
public import LogRank.GroupFourier.Weights
public import LogRank.GroupFourier.Rank
public import LogRank.GroupFourier.Fold

/-!
# Logarithmic descent at large weight

Shift the potential by the original bit budget B. Its lower bound is
then B at every stage and its upper bound is 3Br. This removes any
logarithmic dependence on B from the number of stages.
-/
@[expose] public section
noncomputable section
open scoped Classical
open Finset Real
namespace LogRank.GroupBranch

open GroupEntropy GroupEntropy.Table

variable {G A : Type} [Group G] [Fintype G] [Fintype A]

variable (P : Table G A) (f : G → Bool) {B K : ℝ}

def height (B : ℝ) := B + P.potential (value f)

def rounds (B K : ℝ) := 6 * K * B * log (B⁻¹ * height P f B)

lemma height_lower (B : ℝ) : B ≤ height P f B :=
  le_add_of_nonneg_right ((zero_le_one.trans (P.magnitude_one f)).trans
    (P.magnitude_le_potential _))

lemma height_upper (hb : 1 ≤ B) (hi : P.SmallImages (P.active (value f)) B) :
    height P f B ≤ 3 * B * P.magnitude (value f) := by
  unfold height potential
  linarith only [P.logWeight_le hi, le_mul_of_one_le_right (zero_le_one.trans hb)
    (P.magnitude_one f), le_mul_of_one_le_left (zero_le_one.trans (P.magnitude_one f)) hb]

lemma rounds_nn (hb : 1 ≤ B) (hk : 1 ≤ K) : 0 ≤ rounds P f B K := by
  have hb' : 0 < B := zero_lt_one.trans_le hb
  have hk' : 0 < K := zero_lt_one.trans_le hk
  apply mul_nonneg (by positivity)
  exact log_nonneg (by rw [← div_eq_inv_mul, le_div_iff₀ hb', one_mul]; exact height_lower P f B)

lemma rounds_le (hb : 1 ≤ B) (hk : 1 ≤ K)
    (hi : P.SmallImages (P.active (value f)) B) :
    rounds P f B K ≤ 6 * K * B * log (3 * ((productMatrix f).rank : ℝ)) := by
  have hb' : 0 < B := zero_lt_one.trans_le hb
  have hk' : 0 < K := zero_lt_one.trans_le hk
  have hp := hb'.trans_le (height_lower P f B)
  refine mul_le_mul_of_nonneg_left (log_le_log (by positivity) ?_) (by positivity)
  rw [← div_eq_inv_mul, div_le_iff₀ hb']
  linarith only [height_upper P f hb hi,
    mul_le_mul_of_nonneg_left (P.magnitude_le_rank f) hb'.le]

theorem high_step (hb : 1 ≤ B) (hk : 1 ≤ K) (hi : P.SmallImages (P.active (value f)) B)
    (hn : ¬ P.NoFold (P.probability f) (P.active (value f)) K B) :
    ∃ (H : Subgroup G) (g : G), bits H.index ≤ K * B ∧
      rounds (unitaryTable H) (slice f H g) B K + 1 ≤ rounds P f B K := by
  unfold Table.NoFold at hn
  push Not at hn
  obtain ⟨H,hH,hm⟩ := hn
  let Q := unitaryTable H
  obtain ⟨F,hF,g,hg⟩ := P.fold_estimate Q (value f)
  refine ⟨H,g,hH,?_⟩
  have hb' := zero_lt_one.trans_le hb
  have hk' := zero_lt_one.trans_le hk
  have h := hm F hF
  simp only [probability, ← sum_div, ← one_div] at h
  have he := (div_lt_div_iff₀ hk' (P.magnitude_pos f)).mp h
  have hlo := height_lower P f B
  have hl' := height_lower Q (slice f H g) B
  have hc : 1 ≤ 6 * K * B :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hk) hb
  refine Bounded.log_drop (hb'.trans_le hlo) (hb'.trans_le hl') (inv_pos.mpr hb') hc ?_
  have h1 := height_upper P f hb hi
  have h2 := mul_le_mul_of_nonneg_left he.le hb'.le
  have h3 := mul_le_mul_of_nonneg_left hg (mul_nonneg hb'.le hk'.le)
  unfold height at h1 ⊢
  rw [slice_value]
  linarith only [h1,h2,h3]

end LogRank.GroupBranch
