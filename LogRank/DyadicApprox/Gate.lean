module
public import LogRank.DyadicApprox.Clip

/-! Crossed forms for arbitrary nonnegative combinations of binary cuts. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

namespace Clip

def gate (d : G → ℝ) (a b : G) := exp ((d (a+b) - d a - d b) / 2)

def row (d : G → ℝ) (t a : G) := gate d a (t-a)

def form (d : G → ℝ) (u : G → ℝ) (t : G) :=
  ∑ a, ∑ h, row d t h ^ 2 * Cross.pair u t a * Cross.pair u t (a+h)

omit [Fintype G] in
lemma sandwich {d : G → ℝ} (hd : CutPrice d) (t a h : G) :
    row d t a * row d t (a+h) ≤ row d t h ∧ row d t h ≤ 1 := by
  simp only [row, gate, add_sub_cancel, ← exp_add, Real.exp_le_exp, Real.exp_le_one_iff]
  have hx := Cross.triangle hd h (t-h)
  rw [add_sub_cancel] at hx
  constructor
  · linarith only [Cross.quadrilateral hd t a h]
  · linarith only [hx]

lemma psd {d : G → ℝ} (hd : CutPrice d) (h : G) :
    Cross.Positive (fun a b => gate d h (a+b)^2) := by
  obtain ⟨I, _, c, χ, hc, hs, hm, he⟩ := hd
  let γ (i : I) := c i * (1 - χ i h)
  have hγ (i : I) : 0 ≤ γ i := by
    refine mul_nonneg (hc i) ?_
    rcases hs i h with hx|hx <;> norm_num [hx]
  have hk (a b : G) : gate d h (a+b)^2 =
      ∏ i, exp (-(γ i) * (1 - χ i a * χ i b)) := by
    rw [gate, sq, ← exp_add, add_halves, ← exp_sum]
    congr 1
    simp only [he, hm, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold γ
    ring
  simp only [hk]
  exact Cross.positive_prod χ γ hs hγ univ

lemma form_eq (d u : G → ℝ) :
    (∑ t, form d u t) =
      ∑ h, ∑ a, ∑ b, gate d h (a+b)^2 * (u a * u (a+h)) * (u b * u (b+h)) := by
  calc
    _ = ∑ a, ∑ h, ∑ t, row d t h^2 * Cross.pair u t a * Cross.pair u t (a+h) := by
      unfold form
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun h _ => sum_congr rfl fun a _ => ?_
      rw [← sum_shift (a+h) (fun t => row d t h^2 * Cross.pair u t a * Cross.pair u t (a+h))]
      refine sum_congr rfl fun b _ => ?_
      rw [row, Cross.pair, Cross.pair, show a+h+b-h = a+b by abel,
        show a+h+b-a = b+h by abel, add_sub_cancel_left]
      ring

lemma one_le_form {u d : G → ℝ} (hu : ∑ a, u a^2 = 1) (hd : CutPrice d) (h₀ : d 0 = 0) :
    1 ≤ ∑ t, form d u t := by
  let q (h : G) := ∑ a, ∑ b, gate d h (a+b)^2 * (u a * u (a+h)) * (u b * u (b+h))
  have hz : q 0 = 1 := by
    simp only [q, gate, zero_add, h₀, sub_zero, sub_self, zero_div, exp_zero, one_pow,
      one_mul, add_zero, ← sq, ← mul_sum, hu, mul_one]
  rw [form_eq, ← hz]
  exact single_le_sum (f := q) (fun h _ => psd hd h (fun a => u a * u (a+h))) (mem_univ _)

@[simp] lemma corrected_zero (d : G → ℝ) (h : d 0 = 0) : corrected d 0 = 0 := by
  simp [corrected, h, excess]

lemma corrected_gate (hg : ∀ a : G, a + a = 0) (d : G → ℝ) (a b : G) :
    gate (corrected d) a b = gate d a b * exp (-2 * active d a b) := by
  rw [gate, gate, ← exp_add]
  congr 1
  unfold corrected
  linarith only [excess_add hg d a b]

lemma row_le (hg : ∀ a : G, a+a = 0) (d : G → ℝ) (t a : G) :
    row (corrected d) t a ≤ row d t a := by
  rw [row, row, corrected_gate hg]
  exact mul_le_of_le_one_right (exp_pos _).le
    (exp_le_one_iff.mpr (by linarith [active_nn d a (t-a)]))

lemma row_sq (hg : ∀ a : G, a+a = 0) (d : G → ℝ) (t a : G) :
    row d t a ^ 2 * (1 - loss d a (t-a)) = row (corrected d) t a ^ 2 := by
  rw [row, row, corrected_gate hg, mul_pow, sq (exp _), ← exp_add, loss, sub_sub_cancel]
  congr 2
  ring

end Clip
end LogRank.Dyadic
