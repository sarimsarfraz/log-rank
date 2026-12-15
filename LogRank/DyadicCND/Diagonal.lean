module
public import LogRank.DyadicCND.Rows

/-! The crossed form has a unit contribution from the zero difference. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

namespace Cross

variable {p w : Law G} {N : ℕ} {u : G → ℝ}

lemma form_eq (w : Law G) (N : ℕ) (u : G → ℝ) :
    (∑ t, form w N u t) =
      ∑ h, ∑ a, ∑ b, k w N h (a+b)^2 * (u a * u (a+h)) * (u b * u (b+h)) := by
  calc
    _ = ∑ a, ∑ h, ∑ t, weight w N t h^2 * pair u t a * pair u t (a+h) := by
      unfold form
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun h _ => sum_congr rfl fun a _ => ?_
      rw [← sum_shift (a+h) (fun t => weight w N t h^2 * pair u t a * pair u t (a+h))]
      refine sum_congr rfl fun b _ => ?_
      rw [weight, pair, pair, show a+h+b-h = a+b by abel,
        show a+h+b-a = b+h by abel, add_sub_cancel_left]
      ring

lemma amplitude_sum (hu : ∀ a, u a ^ 2 = tilt p w N a) : ∑ a, u a^2 = 1 := by
  simp_rw [hu]
  exact (tilt p w N).total

lemma zero_form (hu : ∀ a, u a ^ 2 = tilt p w N a) :
    (∑ a, ∑ b, k w N 0 (a+b)^2 * (u a * u (a+0)) * (u b * u (b+0))) = 1 := by
  simp only [k, zero_add, price_zero, sub_zero, sub_self, zero_div, exp_zero, one_pow,
    one_mul, add_zero, ← sq, ← mul_sum, amplitude_sum hu, mul_one]

lemma one_le_form (hu : ∀ a, u a ^ 2 = tilt p w N a) (hk : KernelPositive p w N) :
    1 ≤ ∑ t, form w N u t := by
  let q (h : G) := ∑ a, ∑ b, k w N h (a+b)^2 * (u a * u (a+h)) * (u b * u (b+h))
  have h₀ : q 0 = 1 := zero_form hu
  have hn (h : G) : 0 ≤ q h := by
    by_cases hh : h = 0
    · rw [hh, h₀]; norm_num
    refine hk h hh (fun a => u a * u (a+h)) fun a ha => ?_
    rw [← amplitude_support hu, ← amplitude_support hu]
    exact mul_ne_zero_iff.mp ha
  rw [form_eq, ← h₀]
  exact single_le_sum (f := q) (fun x _ => hn x) (mem_univ _)

lemma charge_total (hu : ∀ a, u a ^ 2 = tilt p w N a) (s : ℝ) :
    (∑ t, ∑ a, charge s (weight w N t a) (pair u t a)) = defect p w N + s^2 := by
  let C (a b : G) := (u a * u b)^2 * ((k w N a b - 1)^2 + s^2)
  change ∑ t, ∑ a, C a (t-a) = _
  rw [sum_splits, sum_comm]
  simp only [C, mul_pow, hu, mul_assoc]
  have he : (∑ b, ∑ a, tilt p w N a * (tilt p w N b * ((k w N a b - 1)^2 + s^2))) =
      (tilt p w N).E (fun b => (tilt p w N).E fun a => (k w N a b - 1)^2 + s^2) := by
    simp only [E, mul_sum]
    exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => mul_left_comm _ _ _
  rw [he]
  simp only [E_add, E_const, defect]

end Cross
end LogRank.Dyadic
