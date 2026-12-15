module
public import LogRank.DyadicApprox.Penalty

/-! An unconditional comparison with the crossed form of the clipped price. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

namespace Clip

variable {p w : Law G} {N : ℕ} {u : G → ℝ} {B : ℝ}

lemma row_total {s : ℝ} (hs : 0 ≤ s) (hg : ∀ a : G, a+a = 0)
    {d : G → ℝ} (h₀ : d 0 = 0) (t : G) (u : G → ℝ) :
    2*s*(form (corrected d) u t - (∑ a, row d t a * Cross.pair u t a)^2 - penalty d u t) ≤
      4 * (∑ h, row d t h^2) * ∑ a, Cross.charge s (row d t a) (Cross.pair u t a) := by
  have hh := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ) fun h _ =>
    scalar_cut hs hg h₀ t a h (Cross.pair u t a) (Cross.pair u t (a+h))
  simp only [← mul_sum (a := 2*s), sum_sub_distrib, sum_add_distrib] at hh
  rw [Cross.sum_outer_sq (fun a => row d t a * Cross.pair u t a), penalty_eq d u t,
    Cross.charge_left (row d t) (fun a => Cross.charge s (row d t a) (Cross.pair u t a)),
    Cross.charge_right (row d t) (fun a => Cross.charge s (row d t a) (Cross.pair u t a))] at hh
  unfold form
  linarith only [hh]

lemma row_budget {s : ℝ} (hs : 0 ≤ s) (hg : ∀ a : G, a+a = 0)
    (hf : ∀ a b, 0 < p a → 0 < p b → ∑ x, k w N x (a+b-x)^2 ≤ B)
    (hu : ∀ a, u a ^ 2 = tilt p w N a) (t : G) :
    2*s*(form (corrected (price w N)) u t - Cross.square w N u t - penalty (price w N) u t) ≤
      4 * B * ∑ a, Cross.charge s (Cross.weight w N t a) (Cross.pair u t a) := by
  by_cases he : ∀ a, Cross.pair u t a = 0
  · simp [form, Cross.square, he, Cross.charge, penalty, total]
  push Not at he
  obtain ⟨a,ha⟩ := he
  obtain ⟨ha₁, ha₂⟩ := Cross.pair_support hu ha
  have hb : (∑ j, row (price w N) t j^2) ≤ B := by
    simpa only [row, gate, add_sub_cancel, k] using hf a (t-a) ha₁ ha₂
  exact (row_total hs hg (price_zero w N) t u).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num))
      (sum_nonneg fun _ _ => Cross.charge_nonneg _ _ _))

theorem comparison (hg : ∀ a : G, a+a = 0) (hB : 0 < B)
    (hf : ∀ a b, 0 < p a → 0 < p b → ∑ x, k w N x (a+b-x)^2 ≤ B)
    (hu : ∀ a, u a ^ 2 = tilt p w N a) :
    (∑ t, form (corrected (price w N)) u t) - (∑ t, Cross.square w N u t) -
      (∑ t, penalty (price w N) u t) ≤ 4 * B * √(defect p w N) := by
  refine Cross.optimize hB fun s hs => ?_
  have hh := sum_le_sum (s := univ) fun t _ => row_budget hs hg hf hu t
  simp only [← mul_sum (a := 2*s), ← mul_sum (a := 4*B), sum_sub_distrib,
    Cross.charge_total hu] at hh
  exact hh

end Clip

theorem approximate_cross {p w : Law G} {N : ℕ} {u : G → ℝ} {B : ℝ}
    (hg : ∀ a : G, a+a = 0) (hB : 0 < B)
    (hf : ∀ a b, 0 < p a → 0 < p b → ∑ x, k w N x (a+b-x)^2 ≤ B)
    (hu : ∀ a, u a ^ 2 = tilt p w N a) :
    1 - (∑ t, (∑ a, k w N a (t-a) * u a * u (t-a))^2) ≤
      4 * B * √(defect p w N) + 2 * B * √(priceLoss (price w N) (tilt p w N)) := by
  have ho := Clip.one_le_form (Cross.amplitude_sum hu) (Clip.cut hg (price_zero w N))
    (Clip.corrected_zero _ (price_zero w N))
  have hh := Clip.comparison hg hB hf hu
  have hp := Clip.penalty_bound (splitBound_of_full hB hf) hu hB
  simp only [Cross.square, Cross.weight, Cross.pair, mul_assoc] at hh
  simp only [mul_assoc] at hp ⊢
  linarith only [ho, hh, hp]

end LogRank.Dyadic
