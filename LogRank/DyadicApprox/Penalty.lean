module
public import LogRank.DyadicApprox.Scalar

/-! The loss on the two supported decompositions sums to at most twice the fiber
budget times its root-mean-square under the independent tilted pair. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

namespace Clip

variable {p w : Law G} {N : ℕ} {u : G → ℝ} {B : ℝ}

def total (d u : G → ℝ) (C : G → G → ℝ) (t : G) :=
  ∑ a, row d t a * |Cross.pair u t a| * C a (t-a)

def penalty (d u : G → ℝ) (t : G) :=
  2 * (total d u (fun _ _ => 1) t * total d u (loss d) t)

lemma sum_pair (x c : G → ℝ) :
    (∑ a, ∑ h, x a * x (a+h) * (c a + c (a+h))) =
      2 * ((∑ a, x a * 1) * ∑ a, x a * c a) := by
  have he (a : G) : (∑ h, x a * x (a+h) * (c a + c (a+h))) =
      ∑ b, x a * x b * (c a + c b) :=
    sum_shift a (fun b => x a * x b * (c a + c b))
  have ht (a b : G) : x a * x b * (c a + c b) =
      (x a * c a) * x b + x a * (x b * c b) := by ring
  simp_rw [he]
  simp only [ht, mul_one, sum_add_distrib, ← mul_sum, ← sum_mul]
  ring

lemma penalty_eq (d u : G → ℝ) (t : G) :
    (∑ a, ∑ h, row d t a * |Cross.pair u t a| *
      (row d t (a+h) * |Cross.pair u t (a+h)|) *
        (loss d a (t-a) + loss d (a+h) (t-(a+h)))) = penalty d u t :=
  sum_pair (fun a => row d t a * |Cross.pair u t a|) (fun a => loss d a (t-a))

lemma total_sq (hf : SplitBound p w N B) (hu : ∀ a, u a ^ 2 = tilt p w N a)
    (C : G → G → ℝ) :
    (∑ t, total (price w N) u C t ^ 2) ≤
      B * (tilt p w N).E (fun b => (tilt p w N).E fun a => C a b ^ 2) := by
  have ha : ∀ a, |u a|^2 = tilt p w N a := fun a => (sq_abs _).trans (hu a)
  simpa only [total, row, gate, k, Cross.pair, abs_mul, mul_assoc] using
    hf.scaled (u := fun a => |u a|) ha C

lemma penalty_bound (hf : SplitBound p w N B) (hu : ∀ a, u a ^ 2 = tilt p w N a)
    (hB : 0 < B) :
    (∑ t, penalty (price w N) u t) ≤ 2 * B * √(priceLoss (price w N) (tilt p w N)) := by
  let d := price w N
  let X := total d u (fun _ _ => 1)
  let Y := total d u (loss d)
  let P := priceLoss d (tilt p w N)
  have hP : 0 ≤ P := E_nonneg _ fun _ => E_nonneg _ fun _ => sq_nonneg _
  have hx : ∑ t, X t ^ 2 ≤ B := by
    simpa only [X, d, one_pow, E_const, mul_one] using total_sq hf hu (fun _ _ => 1)
  have hy : ∑ t, Y t ^ 2 ≤ B * P := total_sq hf hu (loss d)
  have hh := (sum_mul_sq_le_sq_mul_sq univ X Y).trans
    (mul_le_mul hx hy (sum_nonneg fun _ _ => sq_nonneg _) hB.le)
  have hl : ∑ t, X t * Y t ≤ B * √P := by
    have hs := Real.le_sqrt_of_sq_le hh
    rw [← mul_assoc, ← sq, sqrt_mul (sq_nonneg _), sqrt_sq hB.le] at hs
    exact hs
  unfold penalty
  rw [← mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left hl (by norm_num)

end Clip
end LogRank.Dyadic
