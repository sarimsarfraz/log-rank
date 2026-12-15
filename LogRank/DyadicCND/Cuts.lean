module
public import LogRank.DyadicCND.Spec

/-!
# Binary cut prices satisfy both tests

Each coordinate of a binary cut contributes a positive semidefinite two-point
kernel. The second test follows by counting a single cut on the four endpoints.
-/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [AddCommGroup G]

namespace Cross

lemma cut_quadratic (a b c : ℝ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    1-a*b + (1-c) + (1-a*b*c) ≤ 1-a + (1-b) + (1-a*c) + (1-b*c) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> norm_num

lemma sub_bit {q : G → ℝ}
    (hq : ∀ a, q a = 1 ∨ q a = -1) (hm : ∀ a b, q (a+b) = q a * q b) (t a : G) :
    q (t-a) = q t * q a := by
  have h := hm (t-a) a
  rw [sub_add_cancel] at h
  rw [h, mul_assoc]
  rcases hq a with ha | ha <;> simp [ha]

lemma triangle {d : G → ℝ} (hd : CutPrice d) (x y : G) : d (x+y) ≤ d x + d y := by
  obtain ⟨I, _, c, χ, hc, hs, hm, he⟩ := hd
  rw [he, he, he, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [hm, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hc i)
  rcases hs i x with hx|hx <;> rcases hs i y with hy|hy <;> norm_num [hx,hy]

lemma quadrilateral {d : G → ℝ} (hd : CutPrice d) (t a h : G) :
    d t + d h + d (t-h) ≤ d a + d (t-a) + d (a+h) + d (t-(a+h)) := by
  obtain ⟨I, _, c, χ, hc, hs, hm, he⟩ := hd
  simp only [he, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have heq := hm i a (t-a)
  rw [add_sub_cancel] at heq
  rw [show t-(a+h) = t-a-h by abel, sub_bit (hs i) (hm i) (t-a) h,
    sub_bit (hs i) (hm i) t h, hm, heq]
  simp only [← mul_add]
  exact mul_le_mul_of_nonneg_left (cut_quadratic _ _ _ (hs i a) (hs i (t-a)) (hs i h)) (hc i)

end Cross

variable [Fintype G] {w : Law G} {N : ℕ}

theorem CutPrice.sandwich (hd : CutPrice (price w N)) (p : Law G) :
    SplitSandwich p w N := by
  intro t a h _ _ _ _
  simp only [k, add_sub_cancel, ← exp_add, Real.exp_le_exp, Real.exp_le_one_iff]
  have hx := Cross.triangle hd h (t-h)
  rw [add_sub_cancel] at hx
  constructor
  · linarith only [Cross.quadrilateral hd t a h]
  · linarith only [hx]

end LogRank.Dyadic
