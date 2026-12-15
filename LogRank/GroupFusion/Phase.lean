module

public import LogRank.TensorTest.Basic

/-!
# Quantitative phase change

We average the projection inequality and two elementary quadratic bounds
directly over the tests. This produces a lower bound on retained test
mass, up to the second moment of the conditional mean. There is no need
to condition separately on rare continuous events.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.GroupFusion

open Parent Fusion

/-- We use the value one at zero only to make this a total function.
Both incoming and outgoing scalars must be nonzero for a successful test. -/
def phase (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)

lemma phase_unit (z : ℂ) : ‖phase z‖ = 1 := by
  by_cases hz : z = 0 <;> simp [phase, hz]

lemma phase_recover (z : ℂ) : ‖z‖ • phase z = z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [Complex.real_smul, phase, ite_eq_right hz]
  exact mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hz)

lemma phase_mul {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    phase (x * y) = phase x * phase y := by
  simp only [phase, ite_eq_right hx, ite_eq_right hy, ite_eq_right (mul_ne_zero hx hy),
    norm_mul, Complex.ofReal_mul, div_mul_div_comm]

def Changed (x y : ℂ) : Prop := x ≠ 0 ∧ y ≠ 0 ∧ 1 ≤ ‖phase x - phase y‖

private lemma projection {x : ℂ} (hx : x ≠ 0) (z : ℂ) :
    ‖z‖ ≤ 2 * inner ℝ (phase x) z + 3 * ‖z‖ * mark (Changed x z) := by
  by_cases hh : Changed x z
  · have h := (abs_le.mp (abs_real_inner_le_norm (phase x) z)).1
    rw [phase_unit, one_mul] at h
    rw [mark_true hh]
    linarith only [h]
  rw [mark_false hh, mul_zero, add_zero]
  by_cases hz : z = 0
  · simp [hz]
  have hs : ‖phase x - phase z‖ < 1 := lt_of_not_ge fun h => hh ⟨hx, hz, h⟩
  have h := pow_le_pow_left₀ (norm_nonneg _) hs.le 2
  rw [norm_sub_sq_real, phase_unit, phase_unit] at h
  have hi : inner ℝ (phase x) z = ‖z‖ * inner ℝ (phase x) (phase z) := by
    rw [← real_inner_smul_right, phase_recover]
  rw [hi]
  linarith only [mul_le_mul_of_nonneg_left h (norm_nonneg z)]

private lemma phase_pointwise {x : ℂ} (hx : x ≠ 0) (z : ℂ) (u : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    c * u ≤ c * u * mark (‖z‖ ≤ u) + 2 * c * inner ℝ (phase x) z +
      c ^ 2 * ‖z‖ ^ 2 + 4 * mark (Changed x z) := by
  have h : u ≤ u * mark (‖z‖ ≤ u) + ‖z‖ := by
    by_cases hz : ‖z‖ ≤ u
    · rw [mark_true hz, mul_one]
      exact le_add_of_nonneg_right (norm_nonneg _)
    rw [mark_false hz, mul_zero, zero_add]
    exact (lt_of_not_ge hz).le
  have hq : c * (3 * ‖z‖ * mark (Changed x z)) ≤
      c ^ 2 * ‖z‖ ^ 2 + 4 * mark (Changed x z) := by
    by_cases hch : Changed x z
    · rw [mark_true hch]
      linarith only [sq_nonneg (c * ‖z‖ - 3 / 2)]
    rw [mark_false hch, mul_zero, mul_zero, mul_zero, add_zero]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left h hc,
    mul_le_mul_of_nonneg_left (projection hx z) hc, hq]

variable {A Ω : Type} [Fintype A] [Fintype Ω]
  {p : Ω → ℝ} {q : A → ℝ} {α u ρ : ℝ}

def mean (q : A → ℝ) (Z : A → ℂ) : ℂ := ∑ a, q a • Z a

lemma avg_inner (q : A → ℝ) (Z : A → ℂ) (x : ℂ) :
    avg q (fun a => inner ℝ x (Z a)) = inner ℝ x (mean q Z) := by
  simp only [avg, mean, inner_sum, real_inner_smul_right]

private lemma inner_quad (x z : ℂ) {c : ℝ} (hc : 0 ≤ c) :
    2 * c * inner ℝ (phase x) z ≤ c ^ 2 + ‖z‖ ^ 2 := by
  have h := (abs_le.mp (abs_real_inner_le_norm (phase x) z)).2
  rw [phase_unit, one_mul] at h
  linarith only [mul_le_mul_of_nonneg_left h hc, sq_nonneg (c - ‖z‖)]

lemma phase_row (hq : IsLaw q) (hu : 0 ≤ u) {c : ℝ} (hc : 0 ≤ c)
    (H : Prop) (x : ℂ) (hx : H → x ≠ 0) (Z : A → ℂ) :
    c * u * mark H ≤
      c * u * avg q (fun a => mark (‖Z a‖ ≤ u)) + (c ^ 2 + ‖mean q Z‖ ^ 2) +
      c ^ 2 * avg q (fun a => ‖Z a‖ ^ 2) +
      4 * avg q (fun a => mark (H ∧ Changed x (Z a))) := by
  by_cases hh : H
  · have h := avg_mono hq (fun a => phase_pointwise (hx hh) (Z a) u hc)
    simp only [avg_const hq, avg_add, avg_smul, avg_inner] at h
    simp only [hh, mark_true, mul_one, true_and]
    linarith only [h, inner_quad x (mean q Z) hc]
  rw [mark_false hh, mul_zero]
  have hs := avg_nonneg hq (fun a => mark_nonneg (‖Z a‖ ≤ u))
  have hb := avg_nonneg hq (fun a => sq_nonneg ‖Z a‖)
  have hw := avg_nonneg hq (fun a => mark_nonneg (H ∧ Changed x (Z a)))
  positivity

lemma avg_on_support (hq : IsLaw q) {F G : A → ℝ} (h : ∀ a, q a ≠ 0 → F a ≤ G a) :
    avg q F ≤ avg q G := by
  refine sum_le_sum fun a _ => ?_
  by_cases ha : q a = 0
  · simp [ha]
  exact mul_le_mul_of_nonneg_left (h a ha) (hq.1 a)

/-- A retained event with nonzero incoming scalar and mass at least `α`
has useful tests with probability at least `(u α / 8)² - ρ`. Here `ρ` bounds
the squared norm of the tested conditional mean in expectation. -/
theorem phase_change (hp : IsLaw p) (hq : IsLaw q) (hα : 0 < α) (hu : 0 < u)
    (H : Ω → Prop) (x : Ω → ℂ) (Z : A → Ω → ℂ)
    (hh : α ≤ avg p (fun ω => mark (H ω))) (hx : ∀ ω, H ω → x ω ≠ 0)
    (hs : ∀ a, q a ≠ 0 → avg p (fun ω => mark (‖Z a ω‖ ≤ u)) ≤ α / 8)
    (hv : ∀ a, q a ≠ 0 → avg p (fun ω => ‖Z a ω‖ ^ 2) ≤ 1)
    (hm : avg p (fun ω => ‖mean q (fun a => Z a ω)‖ ^ 2) ≤ ρ) :
    (u * α / 8) ^ 2 ≤ ρ + avg q (fun a => avg p (fun ω =>
      mark (H ω ∧ Changed (x ω) (Z a ω)))) := by
  let c := u * α / 8
  have hc : 0 < c := by unfold c; positivity
  have hs' : avg p (fun ω => avg q (fun a => mark (‖Z a ω‖ ≤ u))) ≤ α / 8 := by
    rw [avg_comm]
    exact (avg_on_support hq hs).trans_eq (avg_const hq _)
  have hv' : avg p (fun ω => avg q (fun a => ‖Z a ω‖ ^ 2)) ≤ 1 := by
    rw [avg_comm]
    exact (avg_on_support hq hv).trans_eq (avg_const hq _)
  have hρ := (avg_nonneg hp (fun ω => sq_nonneg ‖mean q (fun a => Z a ω)‖)).trans hm
  have h := avg_mono hp (fun ω => phase_row hq hu.le hc.le (H ω) (x ω) (hx ω) (fun a => Z a ω))
  simp only [avg_add, avg_smul, avg_const hp] at h
  rw [avg_comm]
  have he : c * u * α = 8 * c ^ 2 := by unfold c; ring
  change c ^ 2 ≤ _
  linarith only [h, hρ, hm, he, sq_nonneg c, mul_le_mul_of_nonneg_left hh (mul_nonneg hc.le hu.le),
    mul_le_mul_of_nonneg_left hs' (mul_nonneg hc.le hu.le),
    mul_le_mul_of_nonneg_left hv' (sq_nonneg c)]

end LogRank.GroupFusion
