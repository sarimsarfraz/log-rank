module
public import LogRank.MonoidHeat.Baseline

/-!
# Finite likelihood tests

Ratios are only interpreted as densities under absolute continuity.
Adding a positive floor gives a bounded logarithm for tests against
other laws. A test with reference mean at most two has expected log
at most the relative entropy plus one.
-/

@[expose] public section
noncomputable section
namespace LogRank.MonoidHeat
open Entropy Finset Real
open scoped Classical

variable {M : Type} [Fintype M] {μ ν : Law M} {B δ : ℝ}

lemma KL_test (h : μ.AC ν) (f : M → ℝ) (hf : ∀ x, 0 < f x) (he : ν.E f ≤ 2) :
    μ.E (fun x => log (f x)) ≤ μ.KL ν + 1 := by
  have hg := μ.gibbs (fun x => ν x * f x)
    (fun x => mul_nonneg (ν.nn x) (hf x).le) (fun x hx => mul_pos (h x hx) (hf x))
  have hh : μ.E (fun x => log (ν x * f x) - log (μ x)) =
      μ.E (fun x => log (f x)) - μ.KL ν := by
    rw [Law.KL,← Law.E_sub]
    refine μ.E_congr fun x hx => ?_
    rw [log_mul (h x hx).ne' (hf x).ne']
    ring
  rw [hh] at hg
  unfold Law.E at he
  linarith only [hg,he]

def floored (μ ν : Law M) (δ : ℝ) (x : M) : ℝ := μ x / ν x + δ

lemma floor_le (μ ν : Law M) (δ : ℝ) (x : M) : δ ≤ floored μ ν δ x :=
  le_add_of_nonneg_left (div_nonneg (μ.nn x) (ν.nn x))

lemma floored_pos (μ ν : Law M) (hd : 0 < δ) (x : M) : 0 < floored μ ν δ x :=
  hd.trans_le (floor_le μ ν δ x)

lemma floored_le (hb : 1 ≤ B) (hd : δ ≤ 1)
    (hc : ∀ z, μ z ≤ exp (B-1) * ν z) (x : M) : floored μ ν δ x ≤ exp B := by
  have hu : μ x / ν x ≤ exp (B-1) := by
    rcases (ν.nn x).eq_or_lt with h|h
    · rw [← h,div_zero]; exact (exp_pos _).le
    exact (div_le_iff₀ h).mpr (hc x)
  have hl : 1 ≤ exp (B-1) := one_le_exp_iff.mpr (by linarith)
  have hh : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
  unfold floored
  calc
    _ ≤ exp (B-1) * 2 := by linarith only [hu,hd,hl]
    _ ≤ exp (B-1) * exp 1 := mul_le_mul_of_nonneg_left hh (exp_pos _).le
    _ = exp B := by rw [← exp_add, sub_add_cancel]

lemma E_floored_mul (h : μ.AC ν) (δ : ℝ) (f : M → ℝ) :
    ν.E (fun x => floored μ ν δ x * f x) = μ.E f + δ * ν.E f := by
  simp only [Law.E,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have he : ν x * (μ x / ν x) = μ x := by
    rcases (μ.nn x).eq_or_lt with hx|hx
    · rw [← hx, zero_div,mul_zero]
    exact mul_div_cancel₀ _ (h _ hx).ne'
  rw [floored,add_mul,mul_add,← mul_assoc,he]
  ring

lemma E_floored (h : μ.AC ν) (δ : ℝ) : ν.E (floored μ ν δ) = 1 + δ := by
  simpa using E_floored_mul h δ (fun _ => 1)

lemma KL_le_log_floored (h : μ.AC ν) (hd : 0 ≤ δ) :
    μ.KL ν ≤ μ.E (fun x => log (floored μ ν δ x)) := by
  refine μ.E_mono fun x hx => ?_
  rw [← log_div hx.ne' (h x hx).ne']
  exact log_le_log (div_pos hx (h x hx)) (le_add_of_nonneg_right hd)

end LogRank.MonoidHeat
