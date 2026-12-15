module
public import LogRank.Solvable.InverseSpec
public import LogRank.Solvable.BiasBounds

/-!
# Decrease of logarithmic degree potential

A failed test of cost B gives a subnormal refinement whose log-index
is at most B(1+2B). It decreases twice the degree potential by at least
the current Fourier weight divided by B. Since the degree potential is
at most twice the weight times 1+log(r+1), a fixed multiple of its
logarithm decreases by one at each such step.
-/
@[expose] public section
noncomputable section
namespace LogRank.Solvable.High
open GroupEntropy GroupEntropy.Table GroupBranch Real
open scoped Classical

def scale (r : ℕ) : ℝ := 1 + log ((r:ℝ) + 1)

lemma one_le_scale (r : ℕ) : 1 ≤ scale r :=
  le_add_of_nonneg_right (log_nonneg (by simp))

lemma scale_pos (r : ℕ) : 0 < scale r := zero_lt_one.trans_le (one_le_scale r)

lemma bits_le (n : ℕ) : bits n ≤ 2 * log (n:ℝ) := by
  have hh := GroupEntropy.half_le_log_two
  apply (div_le_iff₀ (show 0 < log 2 by linarith only [hh])).mpr
  linarith only [mul_le_mul_of_nonneg_left hh (log_natCast_nonneg n)]

variable {G A : Type} [Group G] [Fintype G] [Fintype A]
  (P : Table G A) (f : G → Bool) {r : ℕ} {B : ℝ}

lemma one_le_potential : 1 ≤ P.degreePotential (value f) :=
  (P.magnitude_one f).trans (P.magnitude_le_degreePotential _)

lemma potential_le (hr : (productMatrix f).rank ≤ r) :
    P.degreePotential (value f) ≤ 2 * scale r * P.magnitude (value f) := by
  refine (P.degreePotential_le_rank f).trans (mul_le_mul_of_nonneg_right ?_ (P.magnitude_pos f).le)
  unfold scale
  linarith only [bits_mono (Products.rank_pos f) hr,bits_le r,log_rank_mono r]

lemma log_potential_le (hr : (productMatrix f).rank ≤ r) :
    log (P.degreePotential (value f)) ≤ 3 * scale r := by
  have hl := scale_pos r
  have hr' := (Products.rank_pos f).trans_le hr
  have hm : P.magnitude (value f) ≤ r := (P.magnitude_le_rank f).trans (Nat.cast_le.mpr hr)
  refine (log_le_log (zero_lt_one.trans_le (one_le_potential P f))
    ((potential_le P f hr).trans (mul_le_mul_of_nonneg_left hm (by positivity)))).trans ?_
  rw [log_mul (by positivity) (by positivity)]
  have ht : log (r:ℝ) ≤ scale r := (log_rank_mono r).trans (le_add_of_nonneg_left zero_le_one)
  linarith only [ht, log_le_sub_one_of_pos (show 0 < 2 * scale r by positivity)]

def rounds (r : ℕ) (B : ℝ) := 4 * B * scale r * log (P.degreePotential (value f))

lemma rounds_nn (r : ℕ) (hb : 1 ≤ B) : 0 ≤ rounds P f r B :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hb))
    (scale_pos _).le) (log_nonneg (one_le_potential P f))

lemma rounds_le (hb : 1 ≤ B) (hr : (productMatrix f).rank ≤ r) :
    rounds P f r B ≤ 12 * B * scale r ^ 2 := by
  have hl := scale_pos r
  have hb' := zero_lt_one.trans_le hb
  exact (mul_le_mul_of_nonneg_left (log_potential_le P f hr)
    (show 0 ≤ 4 * B * scale r by positivity)).trans_eq (by ring)

/-- One step, including the index increase from subnormal refinement. -/
theorem step [Group.IsSolvable G] (hb : 1 ≤ B) (hr : (productMatrix f).rank ≤ r)
    (hn : ¬ P.DegreeNoFold (P.probability f) (P.active (value f)) B B⁻¹) :
    ∃ (H : Subgroup G) (g : G), bits H.index ≤ 6 * B^2 ∧
      rounds (unitaryTable H) (GroupBranch.slice f H g) r B + 1 ≤ rounds P f r B := by
  obtain ⟨H,g,_,hc,hg⟩ := P.degree_fold_violation f hn
  refine ⟨H,g,?_,?_⟩
  · nlinarith only [hb,hc,bits_le H.index]
  have hb' := zero_lt_one.trans_le hb
  have hl := one_le_scale r
  have hh := potential_le P f hr
  have h : 1 ≤ 4 * B * scale r :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hb) hl
  have he := Bounded.log_drop (zero_lt_one.trans_le (one_le_potential P f))
    (zero_lt_one.trans_le (one_le_potential (unitaryTable H) (GroupBranch.slice f H g)))
    zero_lt_one h
  simp only [one_mul] at he
  apply he
  rw [slice_value]
  have hg' := mul_le_mul_of_nonneg_left hg.le hb'.le
  rw [mul_add,← mul_assoc B B⁻¹, mul_inv_cancel₀ hb'.ne', one_mul] at hg'
  linarith only [hh,mul_le_mul_of_nonneg_left hg' (zero_le_one.trans hl)]

end LogRank.Solvable.High
